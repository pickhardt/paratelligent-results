# Floating-point test: inner products of the 21 length gradients at the Klein quartic from Riera's series
#   <grad a, grad b> = (2/pi) (l delta_ab + sum over lifts of b modulo the translation of a of u log|(u+1)/(u-1)| - 2),
# compared with (1) the bound 2.601 derived in Lean and (2) Wolpert's identity
#   W G^+ W^T = G with W = 2 cos(angle) (crossing signs), which says that the twist vectors are the turned gradients.
import io,contextlib,numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    import reference as r
s,o=r.s,r.o; l=8*s; mv=r.table(s); eta=np.array([1,-1,-1.])
def elements(D):
    seen={}; todo=[(0,np.eye(3))]; top=np.cosh(D)
    while todo:
        nxt=[]
        for v,X in todo:
            for w,g in mv[v]:
                Y=X@g
                if (Y@o*eta)@o>top: continue
                k=(w,)+tuple(np.round(Y@np.array([o,o+r.N[0]*.3,o+r.N[1]*.2]).T,2).ravel()+0.)
                if k not in seen: seen[k]=Y; nxt.append((w,Y))
        todo=nxt
    return np.array([X for k,X in seen.items() if k[0]==0])
G=elements(11.2); disp=np.arccosh(np.maximum(1,(G@o*eta)@o)); tr=(np.trace(G,axis1=1,axis2=2)-1)/2
def fix(n): # orientation-free representative
    n=np.asarray(n); f=np.sign(np.where(np.abs(n[...,1])>1e-6,n[...,1],n[...,2])); return n*f[...,None]
def axis(X): # antisymmetric part of X eta
    A=(X*eta-(X*eta).T)/2; n=np.array([A[1,2],A[0,2],-A[0,1]]); 
    for c in (n,n*[1,-1,-1],n*[1,-1,1],n*[1,1,-1]):
        q=c[1]**2+c[2]**2-c[0]**2
        if q>0 and np.abs(X@(c/np.sqrt(q))-c/np.sqrt(q)).max()<1e-5: return c/np.sqrt(q)
    raise ValueError
near=[]
for X in G[(np.abs(tr-np.cosh(l))<1e-3)&(disp<8.5)]:
    n=fix(axis(X))
    if not any(np.abs(n-m).max()<1e-4 for m in near): near.append(n)
near=np.array(sorted(near,key=lambda n:abs((n*eta)@o))); near=near[np.abs((near*eta)@o)<np.sinh(3.0)]
lab=np.arange(len(near)); gen=G[disp<7.5]
for i in range(len(near)):
    if lab[i]!=i: continue
    im=fix(gen@near[i]); d=np.abs(near[:,None,:]-im[None]).max(2).min(1); lab[(d<1e-3)&(lab>i)]=i
rep=near[np.unique(lab)]; print("closed geodesics of length 8s:",len(rep)); assert len(rep)==21
S=np.zeros((21,21)); W=np.zeros((21,21)); cnt=np.zeros((21,21)); U=np.cosh(5.6)
lines=[fix(G@n) for n in rep]
def distinct(x): # lines are far apart, so nearby normals are equal up to rounding
    x=x[np.argsort(x[:,0]+np.pi*x[:,1])]; keep=np.ones(len(x),bool); key=x[:,0]+np.pi*x[:,1]
    for k in range(1,40):
        d=np.abs(x[k:]-x[:-k]).max(1)<1e-3*(1+np.abs(x[k:]).max(1)*1e-3)
        keep[k:]&=~d
    return x[keep]
lines=[distinct(x) for x in lines]
for a,n in enumerate(rep):
    p=o+(o*eta)@n*n; p/=np.sqrt((p*eta)@p); t=r.cr(n,p)
    for b in range(21):
        m=lines[b]; u=-(m*eta)@n; same=np.abs(np.abs(u)-1)<1e-5
        f=m-u[:,None]*n; q=(f*eta*f).sum(1); x,y=(f*eta)@p,-(f*eta)@t # component along the axis plane
        pos=np.where(~same,np.arctanh(np.clip(np.where(np.abs(x)>np.abs(y),y/np.where(x==0,1,x),x/np.where(y==0,1,y)),-1+1e-15,1-1e-15)),0)
        ok=~same&(pos>=.1234-l/2)&(pos<.1234+l/2)&(np.abs(u)<U); v=np.abs(u[ok]); S[a,b]=(v*np.log((v+1)/np.abs(v-1))-2).sum()
        c=ok&(np.abs(u)<1-1e-6); W[a,b]=(np.abs(u[c])*np.sign(y[c]*u[c])).sum() if c.any() else 0
        cnt[a,b]=ok.sum()
S+=2/(3*U*U)*cnt # tail, from linear growth of the count
Gr=2/np.pi*(l*np.eye(21)+S); print("asymmetry",np.abs(Gr-Gr.T).max())
print("squared norms",np.diag(Gr).min(),np.diag(Gr).max(),"bound 2.601"); ev=np.linalg.eigvalsh((Gr+Gr.T)/2); print("spectrum",np.round(ev,3))
C=W/r.np.cosh(s)*(1+np.cosh(s)); print("crossing integers",sorted(set(np.rint(C).astype(int).ravel())),np.abs(C-np.rint(C)).max(),"antisymmetric",np.abs(C+C.T).max())
w=2*W; T=w@np.linalg.pinv((Gr+Gr.T)/2,rcond=.02)@w.T; print("Wolpert identity error",np.abs(T-Gr).max())
assert np.diag(Gr).max()<2.601 and np.abs(C-np.rint(C)).max()<1e-4 and np.abs(C+C.T).max()<1e-4
assert np.abs(Gr-Gr.T).max()<.02 and np.abs(T-Gr).max()<.05
