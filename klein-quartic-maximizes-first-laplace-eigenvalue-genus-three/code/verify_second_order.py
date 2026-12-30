"""Independent floating-point check of Sections 5, 10 and 11, from the (2,3,7) triangle group only. Needs numpy; runs in seconds."""
import numpy as np, itertools
from math import *
from builtins import pow
# --- neighbourhood of three curves pairwise crossing once: trace boundary of ribbon graph for all 8 sign choices
def faces(sg):
    # darts: (curve i, vertex {i,j} given by other j, end e=+1 forward/-1 backward); cyclic order at vertex by sign
    nxt={}
    for i,j in ((0,1),(1,2),(0,2)):
        o=[(i,j,1),(j,i,sg[(i,j)]),(i,j,-1),(j,i,-sg[(i,j)])]
        for k in range(4): nxt[o[k]]=o[(k+1)%4]
    def opp(d):  # other end of the arc
        i,j,e=d; k=3-i-j; return (i,k,-e)
    D=set(nxt); out=[]
    while D:
        d=d0=next(iter(D)); c=[]
        while True:
            c.append((frozenset(d[:2]),d)); D.discard(d); d=nxt[opp(d)]
            if d==d0: break
        out.append(c)
    return out
ok=True
for t in itertools.product((1,-1),repeat=3):
    f=faces({(0,1):t[0],(1,2):t[1],(0,2):t[2]}); L=sorted(map(len,f)); ok&=(L==[3,3,6])
    tri=[c for c in f if len(c)==3]
    ok&=all(len({v for v,_ in c})==3 for c in tri)
print("8 sign patterns: two triangles + hexagon, each triangle one corner per crossing:",ok)
# --- constants of Section 10
w=.98; R2=tanh(w)**2
print("sup norm const",sqrt(.75/(pi*(1-(1-R2)**3))),"<=0.51")
col=lambda w: atan(sinh(w))+tanh(w)/cosh(w)
print("twist norm",sqrt(8.72/col(w))/2,"<1.28;  280/(4*1.28)=",280/5.12)
t=.065;k=.51*t; q=2*185/(1-k)+2.69*58/(1-k*k); print("quadratic",2*185/(1-k),2.69*58/(1-k*k),"sqrt2*D/t=",sqrt(2)*q*t,"<54; rate",(38.18-540*t)/1450)
# --- Section 11
d=acosh(.5+cos(2*pi/7)); L=8*d; Sy=3.92932
c=2*cos(pi/7)**2/cosh(d/2)**2-1
g2=L/col(1.48); s=21*g2/6
print("L-S",L-Sy,"c",c,"grad^2",g2,"b>",(s-sqrt(s*s-4*56*c*c))/2, "with .529,2.601:",(9.1035-sqrt(9.1035**2-4*56*.529**2))/2)
Rf=lambda e,u:((6*e+4.221*u/2)*(21*e+4.221*u)+4.221*u*(e+.941*u))/u
print("ratios",Rf(.006627,.065**2),Rf(.006627,.14**2),Rf(.012,.14**2),"<2.30")
# --- potential Z and Bergman kernel from the (2,3,7) group
J=np.diag([1.,1.,-1.])
def refl(n): return np.eye(3)-2*np.outer(n,n@J)
al=pi/7
nB=np.array([0,1.,0]); nA=np.array([-sin(al),cos(al),0])  # lines through 0 at angles 0, pi/7
# side C: angle pi/2 with B, pi/3 with A : n=(a,b,s), <n,nB>=0 -> b=0 ; |<n,nA>|=1/2 -> a sin al=1/2
a=.5/sin(al); nC=np.array([a,0,sqrt(a*a-1)])
gens=[refl(nA),refl(nB),refl(nC)]
F=[((1,6),(0,6)),((1,0),(0,6)),((0,1),(1,0))]
F=[np.array(m) for m in F]
def canon(m):
    m=m%7
    for x in m.flat:
        if x: return tuple((m*pow(int(x),-1,7)%7).flat)
# BFS over group elements by displacement of an interior point
vA=np.array([0,0,1.])
P0=np.array([.13,.03,0]);P0[2]=sqrt(1+P0[0]**2+P0[1]**2)
RAD=7.6
key=lambda g:tuple(np.round(g@P0,5))
seen={key(np.eye(3)):0}; G=[np.eye(3)]; I=[canon(np.eye(2,dtype=int))]; par=[1]; fr=[0]
while fr:
    nf=[]
    for i in fr:
        for h,m,_ in zip(gens,F,range(3)):
            g=G[i]@h
            if (g@P0)[2]>cosh(RAD): continue
            kk=key(g)
            if kk in seen: continue
            seen[kk]=len(G); nf.append(len(G)); G.append(g); I.append(canon(np.array(I[i]).reshape(2,2)@m)); par.append(-par[i])
    fr=nf
G=np.array(G); par=np.array(par); Id=np.array([x==canon(np.eye(2,dtype=int)) for x in I])
print("group elements",len(G),"deck elements",Id.sum(),"orientation ok",all(par[Id]==1))
tr=[ (np.trace(g)-1)/2 for g in G[Id]]; tr=sorted(x for x in tr if x>1.001); print("systole from deck group",acosh(tr[0]),"L",L)
# a shortest deck element gives an axis normal; its orbit is all lifts of the 21 curves
DE=[g for g in G[Id] if abs((np.trace(g)-1)/2-cosh(L))<1e-4]
g=min(DE,key=lambda g:(g@P0)[2]); ev,V=np.linalg.eig(g); n=np.real(V[:,np.argmin(abs(ev-1))]); n/=sqrt(n@J@n)
N=G@n; N=N*np.sign(N[:,2]+1e-9*N[:,0]+1e-10*N[:,1])[:,None]; labels=I
_,ix=np.unique(np.round(N,4),axis=0,return_index=True); NU=N[ix]; NU=NU[abs(NU[:,2])<sinh(RAD-2.2)]
f=lambda u:(1-u*(pi/2-np.arctan(u)))/pi
def Z(X,NN): return f(abs(X@J@NN.T)).sum(1)
# sample the fundamental triangle in Klein-projective barycentrics
def meet(a,b):
    v=np.cross(J@a,J@b); v/=sqrt(-(v@J@v)); return v*np.sign(v[2])
T=[meet(nA,nB),meet(nB,nC),meet(nA,nC)]
B=[(i/40,j/40,(40-i-j)/40) for i in range(41) for j in range(41-i)]
X=np.array([sum(b*t for b,t in zip(bb,T)) for bb in B]); X/=np.sqrt(-np.einsum('ij,jk,ik->i',X,J,X))[:,None]
z=Z(X,NU); print("lifts",len(NU),"Z mean predicted",21*L/(16*pi),"max Z",z.max(),"min",z.min())
# single curve: lifts under deck group only
NG=G[Id]@n; NG=NG*np.sign(NG[:,2]+1e-9*NG[:,0]+1e-10*NG[:,1])[:,None]; NG=np.unique(np.round(NG,4),axis=0); 
Xall=np.concatenate([X@g.T for g in G[(G@P0)[:,2]<cosh(2.2)]]); z1=np.concatenate([Z(x,NG) for x in np.array_split(Xall[::7],60)]); print("max Z_i single curve ~",z1.max())
# Bergman kernel along the curve
def disk(v): return (v[0]+1j*v[1])/(1+v[2])
def su(g):
    # Moebius from three points
    pts=np.array([[0,0,1.]]); w0=disk(g@pts[0]); e=1e-3; p=np.array([sinh(e),0,cosh(e)]); w1=disk(g@p); z1=disk(p)
    u=((w1-w0)/(1-np.conj(w0)*w1))/z1; return u/abs(u),w0   # w=(u z+w0)/(1+conj(w0) u z)
deck=[su(g) for g in G[Id]]; U=np.array([x[0] for x in deck]); W=np.array([x[1] for x in deck])
def K(z):
    den=1+np.conj(W)*U*z; wz=(U*z+W)/den; dw=U*(1-abs(W)**2)/den**2
    return (3/(4*pi)*(dw*(1-abs(z)**2)/(1-wz*np.conj(z))**2*(1-abs(z)**2)) **2).sum().real
# points on axis near P0
e1=np.cross(J@n,[0,0,1.]) ; 
q=P0-(P0@J@n)*n; q/=sqrt(-(q@J@q)); tau=J@np.cross(n,q); tau/=sqrt(tau@J@tau)
S_=np.linspace(0,L,64,endpoint=False)-L/2
kv=np.array([K(disk(cosh(x)*q+sinh(x)*tau)) for x in S_]); xs=np.array([K(disk(x)) for x in X[::11]])
print("K average",6/(8*pi),"range over triangle",xs.min(),xs.max()," mean on curve",kv.mean())
half=.5*21*L*kv.mean()/6
print("sum r / t^2 leading order: max Z + half trace =",z.max()+half,"<= 4.221"); print("single: ",z1.max(),"+",.5*g2/L,"=",z1.max()+.5*g2/L,"<= 0.941")
