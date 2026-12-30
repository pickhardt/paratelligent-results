from base import *
import sys
if not __debug__: raise RuntimeError("Assertions must be enabled")
N=int(sys.argv[1]);m=50
ctx.cap=120
with open('data'+str(N)) as f:
 l=arb(f.readline().strip())
 coeff=[acb(*r.split()) for r in f]
assert 2.67<l<2.69 and len(coeff)==len(list(modes(N))) and all(abs(a)<20 for a in coeff)
from bounds import bounds
assert N==68 and __debug__
bounds(l,coeff)
def conj(x):return acb_series([a.conjugate() for a in x.coeffs()])
def size(x):return sum(abs(a) for a in x.coeffs())
def horner(f,x):
 y=acb_series([0])
 for a in reversed(f.coeffs()):y=y*x+a
 return y
def integral(x):return sum(a/(k+1) for k,a in enumerate(x.coeffs()) if k%2==0)
X=acb_series([0.5,0.5])
M=acb_mat(8,8)
for s,z,d,speed in [(A,q*unit(t)*X,acb_series([unit(t)]),q),(B,p*X,acb_series([1]),p),(C,h-R*(-j*u*X).exp(),j*(-j*u*X).exp(),R*u)]:
 Z=conj(z);D=conj(d);x=z*Z
 F=[acb_series([0]) for _ in range(8)];T=F.copy();U=F.copy()
 for (n,v,w),a in zip(modes(N),coeff):
  f=radial(n,l,m);P=horner(f,x);Q=horner(f.derivative(),x)
  b=z**n*P;c=conj(b)
  r=z**n*Z*Q
  if n:r+=n*z**(n-1)*P
  y=z**(n+1)*Q
  e=d*r+D*y;g=j*(d*r-D*y);ee=conj(e);gg=conj(g)
  for k in range(8):
   V=v[k,0]*a;W=w[k,0]*a
   F[k]+=b*V+c*W;T[k]+=e*V+ee*W;U[k]+=g*V+gg*W
 if s==C:
  for H,sg in [(F,-1),(U,1)]:
   err=max(size(H[b]+sg*unit(2*arb.pi()*k/3)*H[i]) for i,(b,k) in enumerate(perm(C)))
   assert err<arb("2e-30") and all(a.prec==120 for a in H)
   print('jump',err.str(8),flush=True)
 W=(1-x)*(speed/2)
 assert all(a.prec==120 for a in T+U) and W.prec==120
 S=acb_mat([[integral(W*a*conj(b)) for b in U] for a in T])
 S=S+star(S)
 for g in G:
  if mul(g,s)==mul(B,g):M+=sign(g)*rep(g)*S*star(rep(g))
g0=next(g for g in G if order(g)==8)
cl=[g for g in G if any(mul(g,b)==mul(b,g0) for b in G)]
assert len(cl)==42
J=sum([rep(g)*M*star(rep(g)) for g in cl],acb_mat(8,8))
for k in [1,-1]:
 P=M+J*(k/(7*arb(2).sqrt()))
 assert sum(abs(a)**2 for a in P.entries())>280**2
 print('norm',sum(abs(a)**2 for a in P.entries()).sqrt().str(10))
