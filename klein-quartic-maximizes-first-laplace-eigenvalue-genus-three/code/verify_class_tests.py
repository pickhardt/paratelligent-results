"""Floating-point evaluation of the two class tests of Section 9, from the definition of the column in the paper. Needs numpy."""
import re,os,sys,numpy as np
from math import *
from builtins import pow
D0=os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","lean","Klein")
t_=open(D0+'/ColumnData.lean').read(); D=10**126
amp=t_[t_.index('def amplitudes'):]; pairs=re.findall(r'\((-?\d+), (-?\d+)\)',amp)[:79]
amp=[complex(int(a)/D,int(b)/D) for a,b in pairs]; l=int(re.search(r'def L : Int := (\d+)',t_).group(1))/D
modes=[(n,b) for n in range(69) for b in ([0,1] if n%7==0 else [0])]
assert len(modes)==len(amp)==79
t=pi/7; et=1/sqrt(1-4*sin(t)**2); R=sqrt(et*et-1); p=et-R; q=et*cos(t)-sqrt((et*cos(t))**2-1); w3=np.exp(2j*pi/3)
chi=[None,0,2,1,1,2,0]; inv=lambda a:pow(int(a),5,7)
def rep(g):
    a,b,c,d=g; det=(a*d-b*c)%7; M=np.zeros((8,8),complex)
    for i in range(8):
        r=(1,0) if i==7 else (i,1); u=(a*r[0]+b*r[1])%7; v=(c*r[0]+d*r[1])%7
        j,s=(7,u) if v==0 else (u*inv(v)%7,v); M[j,i]=w3**chi[s*s*inv(det)%7]
    return M
def norm(g):
    f=next(x%7 for x in g if x%7); return tuple(x*inv(f)%7 for x in g)
def mul(x,y): a,b,c,d=x;e,f,g,h=y; return norm((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
G=sorted({norm((a,b,c,d)) for a in range(7) for b in range(7) for c in range(7) for d in range(7) if (a*d-b*c)%7})
sg=lambda g:1 if (g[0]*g[3]-g[1]*g[2])%7 in(1,2,4) else -1
A,B,C=norm((1,-1,0,-1)),norm((1,0,0,-1)),norm((0,1,1,0)); DB=rep(B)
def col(z):   # value, d/dx, d/dy
    F=np.zeros(8,complex);X=F.copy();Y=F.copy();r2=abs(z)**2
    for (n,b),a in zip(modes,amp):
        v=np.zeros(8,complex)
        if b: v[7]=1
        else: v[:7]=np.exp(-2j*t*n*np.arange(7))
        w=DB@v; bk=[1.]
        for k in range(1,51): bk.append(-l*sum((k-i)*bk[i] for i in range(k))/(k*(k+n)))
        f=sum(c*r2**k for k,c in enumerate(bk)); f1=sum(k*c*r2**(k-1) for k,c in enumerate(bk) if k)
        P=z**n*v+z.conjugate()**n*w; F+=a*P*f
        dz=(n*z**(n-1) if n else 0)*v*f+z.conjugate()*f1*P; db=(n*z.conjugate()**(n-1) if n else 0)*w*f+z*f1*P
        X+=a*(dz+db); Y+=a*1j*(dz-db)
    return F,X,Y
z0=.11*np.exp(.17j); F=lambda z:col(z)[0]
e1=max(abs(F(z0.conjugate())-DB@F(z0))); e2=max(abs(F(np.exp(2j*t)*z0.conjugate())-rep(A)@F(z0)))
xs,ws=np.polynomial.legendre.leggauss(16)
def edge(path):
    M=np.zeros((8,8),complex)
    for x,w in zip(xs,ws):
        z,dz=path((x+1)/2); T=dz/abs(dz); N=1j*T; _,X,Y=col(z)
        a=X*T.real+Y*T.imag; b=X*N.real+Y*N.imag; S=np.outer(a,b.conj()); M+=w/2*abs(dz)*(1-abs(z)**2)/2*(S+S.conj().T)
    return M
E=q*np.exp(1j*t); th=np.angle(E-et)%(2*pi)-pi
arc=lambda s:(et-R*np.exp(1j*th*s),-1j*th*R*np.exp(1j*th*s))
zc=arc(.4)[0]; e3=max(abs(F(zc)-rep(C)@F(zc)))
M=np.zeros((8,8),complex)
for s,path in ((A,lambda s:(E*s,E)),(B,lambda s:(complex(p*s),complex(p))),(C,arc)):
    m=edge(path)
    for g in G:
        if mul(g,s)==mul(B,g): U=rep(g); M+=sg(g)*U@m@U.conj().T
J=np.zeros((8,8),complex); n8=0
for g in G:
    if ((g[0]+g[3])**2-6*(g[0]*g[3]-g[1]*g[2]))%7==0: U=rep(g); J+=U@M@U.conj().T; n8+=1
print("symmetry errors",e1,e2,e3,"class size",n8)
print("tests",[np.linalg.norm(M+s*J/(7*sqrt(2))) for s in(1,-1)],"|M|",np.linalg.norm(M),"trace",abs(np.trace(M)))
