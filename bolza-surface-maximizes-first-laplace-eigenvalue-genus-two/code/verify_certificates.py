"""Exact checker for the genus-two crossing certificates. Python standard library."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from math import comb,factorial,lcm
from functools import lru_cache

if not __debug__: raise RuntimeError('Enable assertions when running the verifier')
@lru_cache(None)
def basis(N):
    # F_i=F^1_{i+2} in Kravchuk, Mazac and Pal. Ascending order of powers.
    # p_a = product_{k=0}^{a-1} (lambda+k(k+1))
    polys=[[1]]
    for a in range(N):
        prev=polys[-1]
        polys.append([x+a*(a+1)*y for x,y in zip([0]+prev,prev+[0])])
    out=[]
    for i in range(N+1):
        row=[F(0)]*(N+1)
        for a in range(i+1):
            weight=0
            for b in range(i-a+1):
                c=i-a-b
                # (1-p)_b^2/((2-2p)_b b!)=(-1)^b*C(p-1,b)^2/C(2p-2,b)
                weight+=F((-1)**(a+b)*comb(1+a+c,c)*comb(i+1,b)**2,comb(2*i+2,b))
            weight/=factorial(a)**2
            for k,d in enumerate(polys[a]):row[k]+=weight*d
        assert row[i]==F((-1)**i,factorial(i)**2)
        out.append(row)
    return out

def integers(p):
    k=lcm(*(x.denominator for x in p))
    return [int(x*k) for x in p]

def positive(p,gap):
    # Bernstein subdivision under lambda = gap+t/(1-t). The transformed
    # polynomial on [0,1] is multiplied by (1-t)^N.
    N=len(p)-1
    assert p[N]>0
    c=[sum(p[j]*comb(j,k)*gap**(j-k) for j in range(k,N+1))/comb(N,k) for k in range(N+1)]
    def visit(a,depth):
        if min(a)>0:return (1,depth)
        assert a[0]>0 and a[-1]>0 and depth<256, ('Bernstein test failed',depth)
        # Midpoint de Casteljau, using integers after a common scaling by 2^N.
        left=[a[0]<<N];right=[a[-1]<<N]
        for k in range(1,N+1):
            a=[u+v for u,v in zip(a,a[1:])]
            left.append(a[0]<<(N-k));right.append(a[-1]<<(N-k))
        l,d1=visit(left,depth+1);r,d2=visit(right[::-1],depth+1)
        return l+r,max(d1,d2)
    return visit(integers(c),0)

def dual(data):
    n=data['degree']; B=basis(n)
    gap=F(data['gap'])
    assert gap>=F('3.83888') and n in (19,39,49,59)
    Q,T=([F(v) for v in data[k]] for k in ['Q','T'])
    assert len(T)==len(Q)==n+1
    def poly(u):return [sum(u[j]*B[j][i] for j in range(i,n+1)) for i in range(n+1)]
    pq,pt=poly(Q),poly(T)
    c=[]
    for i,(q,t) in enumerate(zip(Q,T)):
        s=(-1)**i
        c.append(-((1+F(s,2))*q+s*t))
    assert min(c)>=0
    print(f"Dual degree {n}, gap {data['gap']}")
    if n==19:
        assert gap==F('3.83888')
        r=c[0]
        gain=F('.66759')*r
    elif gap==F('3.838886'):
        assert n==39
        r=min(c[3]*(F('.104')/42)**2,c[5]*(F('7.82')/2970)**2)
        gain=r
        print('Low c3, c5, two margins',float(c[3]),float(c[5]),float(pq[0]+c[3]*(F('.104')/42)**2),float(pq[0]+c[5]*(F('7.82')/2970)**2))
    else:
        assert gap==F('3.83889207') and n==39
        r=min(c[3]*2500,c[5]*2500,c[19],c[23]/4,c[27]/900)
        gain=F('1.60e-9')*r
    assert r>0 and pq[0]+gain>0
    print('Q(0), r, gain, final margin',float(pq[0]),float(r),float(gain),float(pq[0]+gain))
    print('Minimum holomorphic coefficient',float(min(c)))
    print('Positive Bernstein leaf counts and max depths Q, T',positive(pq,gap),positive(pt,gap))
    print('Exact dual inequalities passed.')
    return gap

def pd(A):
    # Symmetric Bareiss elimination after clearing a common denominator.
    n=len(A); den=lcm(*(y.denominator for row in A for y in row))
    B=[[int(y*den) for y in row] for row in A]
    last=1
    for k in range(n):
        diag=B[k][k]
        assert diag>0,('nonpositive pivot',k)
        for i in range(k+1,n):
            for j in range(k+1,i+1):
                v,r=divmod(diag*B[i][j]-B[i][k]*B[j][k],last)
                assert r==0
                B[i][j]=v
        last=diag
    return n

def primal(data):
    n=data['degree'];gap=F(data['gap']); B=basis(n)
    h=[F(v) for v in data['h']]
    assert len(h)==n+1 and min(h)>0 and n%2==1
    if n==39 or gap==F('3.838892'):
        assert h[0]<F('.66759')
        assert h[19]+4*h[23]+900*h[27]+(h[3]+h[5])/2500>F('1.6e-9')
        print('Added inequalities satisfied.')
    size=(n+1)//2
    print('Primal degree',n,'gap',data['gap'])
    for typ in ('T','Q'):
        y=[]
        for i,v in enumerate(h):
            s=(-1)**i
            rhs=s*v if typ=='T' else (1+F(s,2))*v-B[i][0]
            y.append((rhs-sum(x*u for x,u in zip(y,B[i])))/B[i][i])
        m0=[[y[i+j] for j in range(size)] for i in range(size)]
        m1=[[y[i+j+1]-gap*y[i+j] for j in range(size)] for i in range(size)]
        print(typ,'positive leading minors for both matrices',pd(m0),pd(m1))
    print('Exact primal feasibility passed for the truncated equations.')
if __name__=='__main__':
    for name in sys.argv[1:] or [Path(__file__).parent/f for f in ('variance.json','ball.json')]:
        d=json.loads(Path(name).read_text())
        (dual if 'Q' in d else primal)(d)
