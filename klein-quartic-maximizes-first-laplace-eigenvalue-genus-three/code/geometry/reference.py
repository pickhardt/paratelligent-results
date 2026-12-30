# Floating-point test: the reference gluing (half-lengths 4s, twists s, cosh s = 1/2+cos(2 pi/7))
# has shortest closed geodesic 8s, the systole of the Klein quartic.
import numpy as np
from collections import Counter
s=np.arccosh(.5+np.cos(2*np.pi/7)); h=4*s
lo=lambda u,v:u[0]*v[0]-u[1]*v[1]-u[2]*v[2]
cr=lambda u,v:np.array([u[1]*v[2]-u[2]*v[1],u[0]*v[2]-u[2]*v[0],-(u[0]*v[1]-u[1]*v[0])])
def roll(n,a):
    f=lambda v:np.cosh(a)*v+(np.cosh(a)-1)*lo(v,n)*n+np.sinh(a)*cr(n,v)
    return np.array([f(e) for e in np.eye(3)]).T
leg=lambda x,n:(x+lo(x,n)*n)/np.sqrt(lo(x,n)**2-1)
org=[(0,0),(0,1),(0,2),(1,2),(1,1),(2,2)]; tgt=[(1,0),(2,0),(3,0),(2,1),(3,2),(3,1)]
c=(np.cosh(h)**2+np.cosh(h))/np.sinh(h)**2; q=np.sqrt(c*c-1); x=(c+c*c)/q
N=[np.array([0,1.,0]),np.array([q,-c,0]),np.array([x,-c,-np.sqrt(1+x*x-c*c)])]
if lo(cr(N[0],N[1]),N[2])>0: N[2]=N[2]*[1,1,-1]
assert all(abs(lo(N[i],N[j])-c)<1e-9 for i,j in ((0,1),(0,2),(1,2)))
f0=[leg(N[(i+2)%3],N[i]) for i in range(3)]; f1=[leg(N[(i+1)%3],N[i]) for i in range(3)]
for i in range(3): assert np.abs(f1[i]-roll(N[i],-h)@f0[i]).max()<1e-8 # half a cuff between feet
B=[roll(N[i],-2*h) for i in range(3)]; assert np.abs(B[2]@B[1]@B[0]-np.eye(3)).max()<1e-6
o=sum(f0)+sum(f1); o/=np.sqrt(lo(o,o))
dist=lambda a,b:np.arccosh(max(1,lo(a,b)))
# the pair of pants is the hexagon and its mirror image in the seam between sides 0 and 1
S=cr(N[0],N[1]); S/=np.sqrt(-lo(S,S)); mirror=lambda v:v+2*lo(v,S)*S
R=max(dist(o,p) for p in f0+f1+[mirror(v) for v in f0+f1])
G=np.diag([1,-1,-1.])
def cross(i,j,u): # carries side j of a neighbour to side i
    n=-N[i]; t=roll(n,u)@f0[i]
    A=np.array([t,n,cr(n,t)]).T; B=np.array([f0[j],N[j],cr(N[j],f0[j])]).T
    return A@G@B.T@G
def table(u): # moves from pants v
    m={v:[(v,roll(N[i],k*2*h)) for i in range(3) for k in (1,-1)] for v in range(4)}
    for a,b in zip(org,tgt):
        m[a[0]].append((b[0],cross(a[1],b[1],u))); m[b[0]].append((a[0],cross(b[1],a[1],u)))
    return m
def inverse(m): # crossings from the two sides must be inverse
    for a,b in zip(org,tgt):
        X=[g for w,g in m[a[0]] if w==b[0]][0]; Y=[g for w,g in m[b[0]] if w==a[0]][0]
        assert np.abs(X@Y-np.eye(3)).max()<1e-6
inverse(table(s))
def lengths(u,top,slack=.5):
    m=table(u); D=top+2*R+slack; out=Counter(); allv=[]
    for v0 in range(4):
        seen={}; todo=[(v0,np.eye(3))]
        while todo:
            nxt=[]
            for v,M in todo:
                for w,g in m[v]:
                    X=M@g; y=X@o
                    if y[0]*o[0]-y[1]*o[1]-y[2]*o[2]>np.cosh(D): continue
                    key=(w,)+tuple(np.round(X.ravel(),3)+0.)
                    if key not in seen: seen[key]=X; nxt.append((w,X))
            todo=nxt
        for k,X in seen.items():
            t=(np.trace(X)-1)/2
            if k[0]==v0 and np.abs(X-np.eye(3)).max()>1e-3: allv.append(np.arccosh(max(1,t)))
    return np.array(allv),R
L,R=lengths(s,4.6)
print("radius",R,"elements",len(L)); print("8s =",8*s,"shortest =",L.min())
print("next lengths:",np.unique(np.round(L[L<5.8],4))[:4])
assert abs(L.min()-8*s)<1e-6
