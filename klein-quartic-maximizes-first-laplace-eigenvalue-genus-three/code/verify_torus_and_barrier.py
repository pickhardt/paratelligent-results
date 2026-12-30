# Sections 4, 7, 10, 11, 12: printed constants, floating point without error bounds.
from mpmath import *
import numpy as np
mp.dps=25
G=mpf('2.6779329066'); S=mpf('3.92932')
def chk(n,ok,v=''): print('PASS' if ok else 'FAIL',n,nstr(v,12) if v!='' else '',flush=True)
# torus triple
R=1.65; g=float(G); c=[0.52629823,-0.41298261,0.40192105,-0.89622959,2.21341254,-2.86687851,1.45422359]
from numpy.polynomial import polynomial as Po
P=np.array(c); q=Po.polymul([1,0,0]+[0]*0,[1]); 
u2=np.zeros(3); fpu=Po.polymul(Po.polymul([1,-1],[1,-1]),P)      # in u=(t/R)^2
ft=np.zeros(2*len(fpu)-1); ft[::2]=fpu; ft=ft/ R**np.arange(len(ft))
d1=Po.polyder(ft); d2=Po.polyder(d1)
f=lambda t:Po.polyval(t,ft); k=lambda t:f(t)+(Po.polyval(t,d2)+np.tanh(t)*Po.polyval(t,d1))/g
x,w=np.polynomial.legendre.leggauss(120); t=R*x; w=R*w
gr=np.linspace(0,R,20001); chk('P>0,k>=0 on grid',Po.polyval((gr/R)**2,P).min()>0 and k(gr).min()>-1e-12,mpf(float(k(gr[:-1]).min())))
M=(w*f(t)*np.cosh(t)).sum(); D=(w*f(t)*k(t)*np.cosh(t)).sum()
chk('M>.99999',M>.99999,mpf(M)); chk('D<.151',D<.151,mpf(D))
sh=np.sinh(t);A=np.outer(w*f(t)*np.cosh(t),w*k(t)*np.cosh(t)); s1=sh[:,None];s2=sh[None,:]
def J(c,n=0):
    B=1-c*c+s1**2+s2**2-2*c*s1*s2
    B1=-2*c-2*s1*s2; B2=-2.0
    if n==0:return (A*B**-.5).sum()
    if n==1:return (A*(-.5)*B**-1.5*B1).sum()
    return (A*(.75*B**-2.5*B1**2-.5*B**-1.5*B2)).sum()
chk("J''(m)>4.9J'(m+.004)",all(J(m,2)>4.9*J(m+.007,1) for m in np.arange(.770,.8181,.003)),mpf(min(J(m,2)/J(m+.007,1) for m in np.arange(.770,.8181,.003))))
chk("J'(.84)<1",J(.84,1)<1,mpf(J(.84,1)))
def Q(T): c=np.cosh(T/6)/(1+np.cosh(T/6)); return D*T+6*J(c)-(M*T)**2/(8*np.pi)
chk('balance at 12.28 >.006',Q(12.28)>.006,mpf(Q(12.28))); 
Ts=np.linspace(3*3.9264,12.28,200); chk('balance decreasing',np.all(np.diff([Q(T) for T in Ts])<0))
a0=mpf('3.9264');b0=mpf('4.23')
chk('4.9 bound',sinh(a0)*sinh(b0/2)/(cosh(a0)-cosh(b0/2))<4.9,sinh(a0)*sinh(b0/2)/(cosh(a0)-cosh(b0/2)))
b=cosh((b0-a0)/2)
chk('m>.77',(cosh(a0/2)-b)/sinh(a0/2)*coth(b0/2)>.77,(cosh(a0/2)-b)/sinh(a0/2)*coth(b0/2)); chk('m0<.82',tanh(b0/4)*coth(a0/2)<.82,tanh(b0/4)*coth(a0/2))
chk('m0-m<.004',(b-1)*sinh(a0)/(sinh(a0/2)*(cosh(a0)-b))<.004,(b-1)*sinh(a0)/(sinh(a0/2)*(cosh(a0)-b)))
# Klein
d=acosh(mpf(1)/2+cos(2*pi/7)); L=8*d; chk('L<3.936',L<3.936,L); chk('L-S<.006627',L-S<mpf('.006627'),L-S); chk('L-3.91>.02594',L-mpf('3.91')>.02594)
h=4*d;C0=cosh(h)/(cosh(h)-1); chk('cosh2d=C0cosh^2(d/2)+sinh^2(d/2)',abs(cosh(2*d)-C0*cosh(d/2)**2-sinh(d/2)**2)<1e-20)
# lengths of the circuits from the half trace product
def half(hs,edges,w):
    # hs dict edge->h ; consecutive edges share vertex; third edge = remaining at vertex
    V={0:(0,1),1:(0,2),2:(0,3),3:(1,2),4:(1,3),5:(2,3)}; T=eye(2); n=len(edges)
    for r in range(n):
        p,i=edges[r-1],edges[r]; v=(set(V[p])&set(V[i])).pop(); kk=[e for e in V if v in V[e] and e not in(p,i)][0]
        C=(cosh(hs[p])*cosh(hs[i])+cosh(hs[kk]))/(sinh(hs[p])*sinh(hs[i])); a=sqrt((C+1)/2);bb=sqrt((C-1)/2)
        T=T*matrix([[a,bb],[bb,a]])*diag([exp(w[r]/2),exp(-w[r]/2)])
    return (T[0,0]+T[1,1])/2
tri=[(0,3,1),(0,4,2),(1,5,2),(3,5,4)];qu=[(0,3,5,2),(0,4,5,1),(1,3,4,2)];hs={i:h for i in range(6)}
vals=[half(hs,q_,[d]*4) for q_ in qu]+[half(hs,t_,[(d+h) if j==r else (d-h) for r in range(3)]) for t_ in tri for j in range(3)]
chk('15 words have half trace cosh h',max(abs(v-cosh(h)) for v in vals)<1e-18,max(abs(v-cosh(h)) for v in vals))
# barrier
w_=mpf('1.48'); chk('grad<2.601',L/(atan(sinh(w_))+tanh(w_)/cosh(w_))<2.601,L/(atan(sinh(w_))+tanh(w_)/cosh(w_)))
cc=2*cos(pi/7)**2/cosh(d/2)**2-1; chk('c>.529',cc>.529,cc)
s=mpf(21)*mpf('2.601')/6; lo=(s-sqrt(s*s-4*56*mpf('.529')**2))/2; chk('b>2.30',lo>2.30,lo)
chk('collar loop',cosh(w_)*cosh(L/4)<cosh(S/2),cosh(S/2)-cosh(w_)*cosh(L/4)); chk('collar return',2*cosh(S/2)**2/(cosh(L/2)-1)>sinh(w_)**2)
chk('.51',sqrt(3/(4*pi*(1-(1-tanh(mpf('.98'))**2)**3)))<.51,sqrt(3/(4*pi*(1-(1-tanh(mpf('.98'))**2)**3))))
t_=mpf('.2');kk=mpf('.51')*t_;bb=(1-kk**2)**-.5; LL=mpf('3.936'); chk('z norm<26',21*sqrt(LL/(2*sqrt(2)*tanh(sqrt(2)*w_)))<26,21*sqrt(LL/(2*sqrt(2)*tanh(sqrt(2)*w_))))
W=mpf('.51')/(sqrt(8)*(1-kk)); Qp=21*LL*mpf('.51')**2/(12*(1-kk**2))+2*kk/(1-kk)*26*W/sqrt(6)
E=bb*(1+kk)*Qp+bb/(2*(1-kk))*(21*LL*mpf('.51')**2/6-mpf('2.30')/LL); Fp=LL*(1+kk)*(bb-1)/t_**2+mpf('.665')*bb/(2*(1-kk))
chk("E'<4.221",E<4.221,E); chk("F'<.941",Fp<.941,Fp); chk('sech^3',2*quad(lambda r:sech(r)**3,[0,w_])>1/mpf('.665'))
Re=lambda e,u:(6*e+mpf('4.221')*u/2)*(21*e+mpf('4.221')*u)+mpf('4.221')*u*(e+mpf('.941')*u)
for e,u in[('.006627','.065'),('.006627','.14'),('.012','.14')]:
    uu=mpf(u)**2; chk(f'R_{e}({u}^2)/u<2.30',Re(mpf(e),uu)/uu<2.30,Re(mpf(e),uu)/uu)
# local
th=pi/7;hh=1/sqrt(1-4*sin(th)**2);RR=sqrt(hh**2-1);p=hh-RR;q=hh*cos(th)-sqrt(hh**2*cos(th)**2-1);u=asin(q*sin(th)/RR)
ml=6*(2*atanh(p)+2*atanh(q)+2*RR*u/(1-q*q)); chk('mirror<8.72',ml<8.72,ml)
gr=8.72/(atan(sinh(mpf('.98')))+tanh(mpf('.98'))/cosh(mpf('.98'))); chk('v<1.28',sqrt(gr)/2<1.28,sqrt(gr)/2)
chk('280/(4*1.28)>54',280/(4*1.28)>54); k0=mpf('.51')*mpf('.065')
# crude form printed: weights 383 and 157
v1=2*mpf('185')/(1-k0);v2=mpf('2.69')*58/(1-k0**2);chk('383,157',v1<=383 and v2<=157,v1); chk('1.415*540*.065<50',1.415*540*.065<50,mpf(1.415*540*.065))
chk('bridge 1.93',mpf('3.92932')/2-.03>1.93,h-mpf('.03')); chk('bridge var',.005+exp(mpf('.225'))*(.095)**2<.017,.005+exp(mpf('.225'))*(.095)**2)
chk('bridge length',2*acosh(cosh(S/2)*exp(-mpf('.017')/8))>L-mpf('.012'),2*acosh(cosh(S/2)*exp(-mpf('.017')/8))-L)
# Marking step
for hc,cm,sm,Dm,Am,Pm,Qm in[(None,'1.305','','.838','.556335','.586','1.16'),(None,'1.289','','.813','.5375','.565','1.15')]:
    chk('row '+cm,sqrt(mpf(cm)**2-1)>=mpf(Dm) and sinh(mpf(Am))<=mpf(Pm) and cosh(mpf(Am))<=mpf(Qm))
H=mpf('2.095');chk('row bound 1',1+4.63/(sinh(mpf('2.04'))*sinh(H))>=1.305,1+4.63/(sinh(mpf('2.04'))*sinh(H))); chk('row bound 2',1+4.63/sinh(H)**2>=1.289,1+4.63/sinh(H)**2)
chk('A1',mpf('.556335')>=mpf('1.0475')-mpf('1.96466')/4-mpf(10)**-20); chk('A2',mpf('.5375')>=mpf('1.0475')-mpf('2.04')/4-mpf(10)**-20)
chk('cosh c>=3.63',cosh(mpf('1.96466'))>=3.63,cosh(mpf('1.96466')))
for Dm,Pm,Qm in(('.838','.586','1.16'),('.813','.565','1.15')):
    D_,P_,Q_=map(mpf,(Dm,Pm,Qm)); a2=2*D_-P_/2; chk('second-order ratio',4*a2*(D_-P_)>=Q_**2,4*a2*(D_-P_)-Q_**2)
