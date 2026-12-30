"""Translate the two rational witnesses to homogeneous integer polynomials.

The translation is outside the Lean proof. Lean checks each output for
nonnegativity on the closed positive quadrant. The subdivision here chooses
a proof layout to limit memory usage. Lean proves each piece independently.
Output goes to generated/, for comparison with the files in ../lean/Bolza.
"""
import json
from math import lcm
from pathlib import Path
from verify_certificates import basis, integers, F, comb

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'generated'
OUT.mkdir(exist_ok=True)
HEADER = """import Signs
namespace Signs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""

def right(p):
    """Coefficients after x is replaced by 2*x+y."""
    q = []
    for a in reversed(p):
        if not q:
            q = [a]
        else:
            q = [a+q[0]] + [2*b+c for b,c in zip(q,q[1:])] + [2*q[-1]]
    return q

def count(p, depth=0):
    if min(p) >= 0:
        return 1
    if depth == 32:
        raise ValueError("subdivision budget exhausted")
    return count(right(p), depth+1) + count(right(p[::-1]), depth+1)

def emit(name, coeffs):
    values = '[\n  ' + ',\n  '.join(map(str,coeffs)) + ']'
    parts = []
    def build(p, term, depth=0):
        if count(p,depth) > 24:
            left = build(right(p), f'(right {term})', depth+1)
            other = build(right(p[::-1]), f'(right (List.reverse {term}))', depth+1)
            return f'(glue {left} {other})'
        nm = f'{name}part{len(parts)+1}'
        parts.append(f'private theorem {nm} : Good {term} := by\n  apply sound {32-depth}\n  decide +kernel\n\n')
        return nm
    conclusion = build(coeffs, name)
    text = HEADER + f'def {name} : List ℤ := {values}\n' + ''.join(parts)
    text += f'theorem {name}_sign : Good {name} := {conclusion}\n#print axioms {name}_sign\nend Signs\n'
    (OUT/(name+'.lean')).write_text(text,encoding='utf-8')

def scale(xs):
    return lcm(*(x.denominator for x in xs))

def witness(name):
    d = json.loads((ROOT/(name+'.json')).read_text())
    g, n = F(d['gap']), d['degree']
    B = basis(n)
    q,t = [list(map(F,d[k])) for k in 'QT']
    def shifted(v):
        p = [sum(v[j]*B[j][i] for j in range(i,n+1)) for i in range(n+1)]
        return [sum(p[j]*comb(j,i)*g**(j-i) for j in range(i,n+1)) for i in range(n+1)]
    a,b = shifted(q),shifted(t)
    emit(name+'Q',integers(a))
    emit(name+'T',integers(b))
    c = [-(1+F((-1)**i,2))*u-(-1)**i*v for i,(u,v) in enumerate(zip(q,t))]
    q0 = sum(x*row[0] for x,row in zip(q,B))
    A, Bt = scale(a), scale(b)
    D = lcm(A,Bt,scale([q0]+c))
    out = ''
    for suffix,v in [('Qmul',D//A),('Tmul',D//Bt),('Const',int(q0*D))]:
        out += f'def {name}{suffix} : ℤ := {v}\n'
    out += 'def '+name+'C : List ℤ := [\n  '+',\n  '.join(str(int(v*D)) for v in c)+']\n\n'
    return out

if __name__ == '__main__':
    weights = witness('variance') + witness('ball')
    (OUT/'Weights.lean').write_text('import Certificates\nnamespace Signs\n'+weights+'end Signs\n',encoding='utf-8')
    (OUT/'Certificates.lean').write_text('import varianceQ\nimport varianceT\nimport ballQ\nimport ballT\n',encoding='utf-8')
