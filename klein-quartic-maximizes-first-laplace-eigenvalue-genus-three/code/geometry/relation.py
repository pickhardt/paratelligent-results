"""Floating-point test of the formulas in NRoll, NShape and NApart (numpy). Not part of the proof."""
import numpy as np
from math import *
rng=np.random.default_rng(1)
G=np.diag([1.,-1,-1]); lo=lambda u,v:u@G@v
cr=lambda u,v:np.array([u[1]*v[2]-u[2]*v[1],u[0]*v[2]-u[2]*v[0],-(u[0]*v[1]-u[1]*v[0])])
def roll(n,a): return np.array([cosh(a)*e+(cosh(a)-1)*lo(e,n)*n+sinh(a)*cr(n,e) for e in np.eye(3)]).T
def flip(s): return np.array([e+2*lo(e,s)*s for e in np.eye(3)]).T
tr=[0,0]
for _ in range(2000):
    n=rng.normal(size=3);
    if lo(n,n)>-.05: continue
    n/=sqrt(-lo(n,n)); m=rng.normal(size=3)
    if lo(m,m)>-.05: continue
    m/=sqrt(-lo(m,m)); a,b=rng.normal(size=2)*2; c=lo(n,m)
    T=np.trace(roll(n,a)@roll(m,b))
    e=[4*(cosh(a/2)*cosh(b/2)+s*c*sinh(a/2)*sinh(b/2))**2-1 for s in(1,-1)]
    for i in(0,1): tr[i]=max(tr[i],abs(T-e[i])/(1+abs(T)))
print('trace identity: error with +,',tr[0],' with - (used)',tr[1])
# frame o,s,n with handedness
o=np.array([1.,0,0]);s=np.array([0,1.,0]);n=np.array([0,0,1.])
print('cr n o',cr(n,o),'cr n s',cr(n,s))
h,k,d=2.0,2.05,1.1
s1=sinh(h)*o-cosh(h)*s; o2=cosh(d)*o-sinh(d)*n; n1=sinh(d)*o-cosh(d)*n; s2=sinh(k)*o2-cosh(k)*s
for sg in(1,-1):
  print('seam reflections against translation, sign',sg,abs(flip(s1)@flip(s)-roll(n,sg*2*h)).max(),abs(flip(s2)@flip(s)-roll(n1,sg*2*k)).max())
print('lo n n1',lo(n,n1),cosh(d))
# admissible c: range
lohi=[cosh(1.96466),cosh(2.095)]
vals=[(x*y-z)/sqrt((x*x-1)*(y*y-1)) for x in lohi for y in lohi for z in lohi]
print('excluded crossing case: |<n,m>| between',min(vals),'and',max(vals),'(disjoint axes need at least 1)')
sh=lambda c:sqrt(c*c-1)
g=np.linspace(3.62,4.16,13)
print('largest cosh of a seam',max((x*y+z)/(sh(x)*sh(y)) for x in g for y in g for z in g),'(Lean uses 1.44)')
print('smallest cosh between two cuff lifts',min((x*y+3.62)/(sh(x)*sh(y)) for x in g for y in g),'(Lean uses 1.22)')
