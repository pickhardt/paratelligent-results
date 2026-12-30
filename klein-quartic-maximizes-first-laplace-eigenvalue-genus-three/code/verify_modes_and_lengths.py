# Sections 2, 3, 5: witnesses in exact arithmetic (sympy), printed constants in mpmath without error bounds.
from mpmath import *
import json,sys
mp.dps=40
G=mpf('2.6779329066'); S=mpf('3.92932')
def chk(n,ok,v=''): print('PASS' if ok else 'FAIL',n,nstr(v,12) if v!='' else '')
# Section 2
import os
base=os.path.join(os.path.dirname(os.path.abspath(__file__)),'data','')
def rf_(a,k): return rf(a,k)
def F(i,x):
    p=i+2; s=mpf(0)
    for a in range(i+1):
        pr=mpf(1)
        for k in range(a): pr*=x+k+k*k
        for b in range(i-a+1):
            c=i-a-b
            s+=(-1)**a*rf(2+a,c)*rf(1-p,b)**2/(factorial(c)*rf(2-2*p,b)*factorial(b)*factorial(a)**2)*pr
    return s
x=mpf('1.7'); chk('F1',abs(F(1,x)-(1-x))<1e-30); chk('F3',abs(F(3,x)-(mpf(2)/7-13*x/21+5*x**2/18-x**3/36))<1e-30)
import sys; sys.dont_write_bytecode=True; sys.path.insert(0,base)
from basis_functions import basis
from fractions import Fraction as Fr
def load(n):
    d=json.load(open(base+n)); return [Fr(q) for q in d['Q']],[Fr(q) for q in d['T']]
def poly(w):
    B=basis(len(w)-1); out=[Fr(0)]*len(w)
    for q,r in zip(w,B):
        for k,c in enumerate(r): out[k]+=q*c
    return out
from sympy import Poly,symbols,Rational,count_roots
X=symbols('x')
def positive(p,lo):
    P=Poly([Rational(c.numerator,c.denominator) for c in reversed(p)],X)
    g=Rational(26779329066,10**10)
    return P.count_roots(g,None)==0 and P.eval(g)>0
for n in ['variance.json','first.json']:
    q,t=load(n); Q=poly(q);T=poly(t)
    c=[-(1+Fr((-1)**i,3))*q[i]-(-1)**i*t[i] for i in range(len(q))]
    chk(n+' positivity on [G,inf) (Sturm)',positive(Q,G) and positive(T,G))
    if n[0]=='v':
        chk('c_i>=0',all(v>=0 for v in c)); chk('Q(0)+.750064c0>0',Q[0]+Fr('0.750064')*c[0]>0,float(Q[0]+Fr('0.750064')*c[0]))
        den=-Q[0]-Fr(3,4)*c[0]; chk('W denominator>0',den>0)
        W=[v/den for v in T]
    else:
        chk('only c1<0',[i for i,v in enumerate(c) if v<0]==[1]); chk('Q(0)+1.49918c1>0',Q[0]+Fr('1.49918')*c[1]>0,float(Q[0]+Fr('1.49918')*c[1]))
B=basis(3)
P=[Fr(0)]*(len(W))
for k in range(4): P[k]+=-(B[1][k])+Fr(3,4)*B[3][k]
def sub(a,b): return [u-v for u,v in zip(a,b)]
gq=Fr('2.6779329066'); L=Fr('2.698')
def ev(p,x): 
    s=Fr(0)
    for c in reversed(p): s=s*x+c
    return s
def nroots(p,a,b):
    PP=Poly([Rational(c.numerator,c.denominator) for c in reversed(p)],X); r=lambda z:Rational(z.numerator,z.denominator) if z is not None else None
    return PP.count_roots(r(a),r(b))
chk('P>0 on [G,L]',nroots(P,gq,L)==0 and ev(P,gq)>0)
xmP=[Fr(0)]*(len(W)+1)
for k,cf in enumerate(P[:4]): xmP[k+1]+=1240*cf; xmP[k]-=1240*gq*cf
D=sub(W+[Fr(0)],xmP); chk('W>=1240(x-G)P on [G,L]',nroots(D,gq,L)==0 and ev(D,gq)>0)
D=sub([Fr('0.045')*w for w in W],P); chk('P<=.045W on [L,inf)',nroots(D,L,None)==0 and ev(D,L)>0)
chk('4/3H0-1<.000256/3',mpf('0.750064')*4/3-1<=mpf('.000256')/3+mpf(10)**-30)
m=findroot(lambda m:m-1.5-sqrt(6*mpf('.000547')*m),1.57); chk('m<1.58',m<1.58,m); chk('corr<.0721',sqrt(6*mpf('.000547')*m)<.0721,sqrt(6*mpf('.000547')*m))
chk('P form >.462',mpf('1.49918')-mpf('.0721')-mpf(9)/4*mpf('.4287')>.462,mpf('1.49918')-mpf('.0721')-mpf(9)/4*mpf('.4287'))
chk('final <.0142',8/(1240*mpf('.462'))<.0142,8/(1240*mpf('.462')))
# Section 3
R=mpf('1.879296'); co=dict(zip([2,4,6,8,10],map(mpf,['1','-1.31029','1.01940','-.50633','.11771'])))
f=lambda x:sum(c*x**k for k,c in co.items()); df=lambda x:sum(k*c*x**(k-1) for k,c in co.items()); I=lambda g:quad(lambda x:g(x)*cosh(R*x),[0,.5,1])
M=I(lambda x:1); xi=M*I(lambda x:df(x)**2)/(R**2*(M*I(lambda x:f(x)**2)-I(f)**2)); chk('xi<2.677930',xi<mpf('2.677930'),xi)
chk('4pi/sinh R>S',4*pi/sinh(R)>S,4*pi/sinh(R))
chk('one intersection',cosh(mpf('2.275'))**2<cosh(S),cosh(S)-cosh(mpf('2.275'))**2)
# Section 5
R9=mpf('.9'); chk('2.617',pi**2/(4*R9**2)*0+pi**2/(2*R9)**2*(quad(lambda r:cos(pi*r/(2*R9))**2*cosh(r),[0,R9])/quad(lambda r:sin(pi*r/(2*R9))**2*cosh(r),[0,R9]))<2.617,pi**2/(2*R9)**2*(quad(lambda r:cos(pi*r/(2*R9))**2*cosh(r),[0,R9])/quad(lambda r:sin(pi*r/(2*R9))**2*cosh(r),[0,R9])))
chk('2pi/sinh .9>6.12',2*pi/sinh(R9)>6.12,2*pi/sinh(R9))
PP=3*mpf('4.55'); QQ=3*mpf('4.23'); chk('hexagon 9.92',12*acosh(sqrt(cosh(QQ/12)**2-.75))<9.92,12*acosh(sqrt(cosh(QQ/12)**2-.75))); chk('11.40 (wider range 4.55)',12*acosh(sqrt(cosh(PP/12)**2-.75))<11.40,12*acosh(sqrt(cosh(PP/12)**2-.75)))
chk('hexagon-triangle',cosh(S/6)**2+cosh(S/12)**2-cosh(mpf('4.23')/4)**2>.0013,cosh(S/6)**2+cosh(S/12)**2-cosh(mpf('4.23')/4)**2)
v=(3*mpf('4.23')-6*acosh(2*cosh(S/6)))/2; chk('1.72',v<1.72,v)
def corner(a,b,k): return max(cosh(u)*cosh(w)-k*sinh(u)*sinh(w) for u in(a,b) for w in(a,b))
v=corner(S/2,mpf('2.02'),cos(pi/5)); chk('5-clique',v<=3.619 and 3.619<cosh(S/2),v)
v=corner(mpf('1.9632'),mpf('2.115'),sqrt(3)/2); chk('6-clique',v<3.25 and 3.25<cosh(mpf('1.9632')),v)
chk('torus sum contradiction',6*acosh(cosh(S/2)-.5)>6*acosh(cosh(mpf('4.23')/2)/2))
