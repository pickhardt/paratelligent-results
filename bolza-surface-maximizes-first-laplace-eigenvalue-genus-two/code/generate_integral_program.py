"""Optional regeneration of IntegralRule.lean and IntegralProgram.lean.

Requires Python 3 with mpmath. Call from any directory. The Lean checks use
only the emitted definitions, never this script or floating-point arithmetic.
The coefficient and index data are by Aditya Reddy Pullagurla, 2026 (MIT,
see PULLAGURLA-LICENSE.txt). Leave every decimal as an exact fraction.
Output goes to generated/, for comparison with the files in ../lean/Bolza.
"""
import hashlib
from pathlib import Path
from fractions import Fraction as F
import mpmath as mp
import json
here=Path(__file__).resolve().parent
out=here/'generated'
out.mkdir(exist_ok=True)
mp.mp.dps=100
S=10**60
n,w=mp.gauss_quadrature(80,'legendre')
n=[int(mp.nint((1+x)*S/2)) for x in n]
w=[int(mp.nint(x*S/2)) for x in w]
w[0]+=S-sum(w)
(out/'IntegralRule.lean').write_text('''import Mathlib.Data.Real.Basic
namespace Bolza.Gauss
def den : ℤ := 10^60
def nodeN : List ℤ := ['''+',\n'.join(map(str,n))+''']
def weightN : List ℤ := ['''+',\n'.join(map(str,w))+''']
end Bolza.Gauss
''')
# Compile formulas to Bolza.Cub.Op. Every operation is real. Complex pairs
# are expanded before emission, with conjugation implemented by a sign.
code=[]
seen={}
class A:
    def __init__(self,key):
        if not isinstance(key,tuple):
            n=F(key)*S
            assert n.denominator==1
            key=('const',n.numerator)
        if key not in seen:
            seen[key]=len(code)
            code.append(key)
        self.i=seen[key]
    def __neg__(self):
        if self.i==zero.i:return zero
        return A(('neg',self.i))
    def __add__(self,v):
        if isinstance(v,Z):return NotImplemented
        v=num(v)
        if self.i==zero.i:return v
        if v.i==zero.i:return self
        return A(('add',self.i,v.i))
    __radd__=__add__
    def __sub__(self,v):return self+(-num(v))
    def __rsub__(self,v):return num(v)+(-self)
    def __mul__(self,v):
        if isinstance(v,Z):return NotImplemented
        v=num(v)
        if self.i==zero.i or v.i==zero.i:return zero
        if self.i==one.i:return v
        if v.i==one.i:return self
        return A(('mul',self.i,v.i))
    __rmul__=__mul__
    def __truediv__(self,v):return self*num(v).inv()
    def __rtruediv__(self,v):return num(v)*self.inv()
    def inv(self):return A(('inv',self.i))
    def geom(self):return A(('geom',self.i))
    def sqrt(self):return A(('sqrt',self.i))
def num(v):return v if isinstance(v,A) else A(v)
zero,one=A(0),A(1)
class Z:
    def __init__(self,x,y=0):self.x,self.y=num(x),num(y)
    def conj(self):return Z(self.x,-self.y)
    def __neg__(self):return Z(-self.x,-self.y)
    def __add__(self,o):
        if not isinstance(o,Z):o=Z(o)
        return Z(self.x+o.x,self.y+o.y)
    __radd__=__add__
    def __sub__(self,o):return self+(-o)
    def __mul__(self,o):
        if isinstance(o,Z):return Z(self.x*o.x-self.y*o.y,self.y*o.x+self.x*o.y)
        return Z(self.x*o,self.y*o)
    __rmul__=__mul__
def sq(z):return z.x*z.x+z.y*z.y

raw=(here/'bolza_certificates.json').read_bytes()
if hashlib.sha256(raw).hexdigest() != 'a9434fe8cb28cde6ebe6fb232390c7080e2eff87d54d3cb7e3405fc22115e2f8':
    raise ValueError('unexpected mode-data digest')
data=json.loads(raw)
def modes(key,groups):
    c=data[key]
    coeff=iter(c['coeffs'])
    out=[]
    for group in groups:
        block=[]
        for m in c[group+'_list']:
            u=A(next(coeff))
            if key=='Q_minus':
                block.append((m,u))
                continue
            v=[u]
            for n in range(24):
                v.append(((2*n*(m+n)-A(c['lam']))*v[n]-(n-1)*(m+n-1)*(v[n-1] if n else 0))/((n+1)*(m+n+1)))
            block.append((m,v,[i*v[i] for i in range(1,25)]))
        out.append(block)
    assert next(coeff,None) is None
    return out

b=A(2).sqrt()-1
p=b.sqrt()/(1+(1-b).sqrt())
d=(1-p*p)/(2*b*p)
end=1/(d+(d*d-1).sqrt())
half=A('0.5')
third=A(3).inv()
sqrt3=A(3).sqrt()
T3,T1=modes('T1u',['m3','m1'])
U1,U3=modes('rho4D',['m01','m23'])
E1,E2=modes('Eg',['m1','m2'])
Q3,Q1=modes('Q_minus',['n3','n1'])
# The first two slots after the static code are the real coordinates on
# [0,1]^2. Every reciprocal below uses .geom, x ↦ 1/(1+x), for which the
# analytic checker verifies convergence on both prescribed disks.
start=len(code)
r,u=A(('var',0)),A(('var',1))
t=u*end
invD=(p*p*t*t).geom()
J=96*r*end*p*(1-p*p)*(1-t*t)*invD*invD
z=r*Z(p*(1+t*t),t*(1-p*p))*invD
s=sq(z)
H=(1-s)*(1-s)*A('0.25')
invS=(-s).geom()
invH=4*invS*invS
zm=[Z(1)]
for m in range(40):zm.append(zm[-1]*z)
I=Z(0,1)
def poly(v):
    x=zero
    for a in reversed(v):x=a+s*x
    return x
def field(block,second=False):
    f=zero;g=Z(0)
    for m,Fv,Gv in block:
        e=Z(1) if not second else (-I if m%8==2 else I)
        v=(e*zm[m]).x
        R=poly(Fv)
        f+=v*R
        g+=v*poly(Gv)*z.conj()
        if m:g+=m*e*zm[m-1]*R*half
    return f,g
def pair(block,k):
    return sq(sum(poly(v)*(zm[m] if m%8==k else zm[m].conj()) for m,v,_ in block))
# f and h are real columns, g and l their Wirtinger derivatives.
# The four real u components enter only through two squared complex moduli.
f,g=zip(field(T1),field(T1,True),field(T3))
h,l=zip(field(E1),field(E2))
q=[sum(c*zm[m] for m,c in Q1),-I*sum((-1)**(m//4)*c*zm[m] for m,c in Q1),sum(c*zm[m] for m,c in Q3)]
mu=[H*v.conj() for v in q]
M=sum(map(sq,mu))*third
B=sum(x*x for x in f)
D=4*sum(map(sq,g))
split=-8*(-I*(mu[2]*g[0]*g[1]+mu[0]*g[1]*g[2]-mu[1]*g[2]*g[0])).x
v=-sqrt3*l[0]*half
coupling=-8*(mu[0]*g[0]*(v-l[1]*half)+mu[1]*g[1]*(v+l[1]*half)+mu[2]*g[2]*l[1]).x
# I_0 through I_9 and the independent area integrand. J includes all
# 96 triangles. The hyperbolic area element contributes the extra 1/H
# except for Dirichlet energy and V, both integrated in Euclidean measure.
indices=[(J*x).i for x in (B*invH,D,(pair(U1,1)+pair(U3,3))*invH,sum(x*x for x in h)*invH,
        4*sum(map(sq,l)),3*M*invH,split,2*M*D*third,M*B*invH*third,coupling,invH)]
assert not {op[0] for op in code[start+2:]} & {'inv','sqrt','var'}
src='''import IntegralCode
/-! Trial densities generated by integral_data.py. Instructions up to the
input slots are evaluated once, using the exact real recurrence. The two
input registers are the radius and the normalized boundary parameter. -/
namespace Bolza.Cub
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
'''
def chunks(seq,prefix):
    global src
    names=[]
    for j in range(0,len(seq),100):
        name=prefix+str(j//100)
        names.append(name)
        ops=['.'+op[0]+' '+' '.join(str(i) if i>=0 else '('+str(i)+')' for i in op[1:]) for op in seq[j:j+100]]
        src+='private def '+name+' : List Op := [\n'+',\n'.join('  '+o for o in ops)+']\n'
    return '['+', '.join(names)+'].flatten'
a=chunks(code[:start],'staticBlock')
c=chunks(code[start+2:],'pointBlock')
src+=f'''
def trial : Program where
  setup := {a}
  code := {c}
  out := {indices}
end Bolza.Cub
'''
(out/'IntegralProgram.lean').write_text(src)
print('initial',start,'dynamic',len(code)-start-2,'outputs',indices)
