# Section 3.2: the three trace rows. Signs by Sturm sequences, values in mpmath.
from mpmath import *
import numpy as np, os
from fractions import Fraction
mp.dps=50
G=mpf('2.6779329066');S=mpf('3.92932'); D0=os.path.join(os.path.dirname(os.path.abspath(__file__)),'data','')
def chk(n,ok,v=''): print('PASS' if ok else 'FAIL',n,nstr(v,12) if v!='' else '',flush=True)
def her(n):
    a=[1];b=[0,2]
    if n==0:return a
    for k in range(1,n): a,b=b,[ (2*b[i-1] if i>0 else 0)-(2*k*a[i] if i<len(a) else 0) for i in range(len(b)+1)]
    return b
s=mpf(4)/5
xs,ws=np.polynomial.legendre.leggauss(40)
def gl(f,a,b,n):
    h=(b-a)/n; tot=mpf(0)
    for i in range(n): 
        for x,w in zip(xs,ws): tot+=mpf(w)*f(a+h*(i+(mpf(x)+1)/2))*h/2
    return tot
for name,r,D,sm,wts in [('4.09','4.09',169,'16.51',{'4.00':'.470','4.04':'.234'}),('4.12','4.12',143,'17.15',{'4.00':'.526','4.08':'.142'}),('4.19','4.19',105,'18.09',{})]:
    fn=D0+name+'.txt'
    if not os.path.exists(fn): print('no data file for',name); continue
    a=[Fraction(t) for t in open(fn).read().split()]
    pp=[Fraction(0)]*16;pm=[Fraction(0)]*16
    for j,c in enumerate(a):
        H=her(2*j)
        for i in range(j+1): pp[i]+=c*H[2*i]; pm[i]+=(-1)**j*c*H[2*i]
    P=[mpf(c.numerator)/c.denominator for c in pp]; M=[mpf(c.numerator)/c.denominator for c in pm]
    hp=lambda x:polyval(P[::-1],x); hm=lambda x:polyval(M[::-1],x)
    u=lambda lam:exp(-(lam-mpf(1)/4)/(2*s*s))*hp((lam-mpf(1)/4)/s**2)
    g=lambda t:s/sqrt(2*pi)*exp(-(s*t)**2/2)*hm((s*t)**2); Wt=lambda t:t*g(t)/sinh(t/2)
    I=gl(lambda x:x*tanh(pi*s*x)*exp(-x*x/2)*hp(x*x),mpf(0),mpf(16),40)
    low=u(0)-mpf('2.56')*I+8*u(G)-mpf('.0142')*D; chk(name+' sum>'+sm,low>mpf(sm),low)
    from sympy import Poly,symbols,Rational
    x=symbols('x'); R=lambda z:Rational(z.numerator,z.denominator)
    PP=Poly([R(c) for c in reversed(pp)],x); PM=Poly([R(c) for c in reversed(pm)],x)
    y0=(Rational(26779329066,10**10)-Rational(1,4))*Rational(25,16); chk(name+' u>=0',PP.count_roots(y0,None)==0 and PP.eval(y0)>0)
    rr=Rational(r)**2*Rational(16,25); chk(name+' g<=0 beyond r',PM.count_roots(rr,None)==0 and PM.eval(rr)<0)
    S2=(Rational('3.92932') if name!='4.04' else Rational('3.9264'))**2*Rational(16,25)
    # B'(t)-s^2 t B<0 : with y=s^2t^2, B'=2 s^2 t p', so 2p'-p<0
    Q=2*PM.diff(x)-PM; chk(name+' decreasing on [S,r]',Q.count_roots(S2,rr)==0 and Q.eval(S2)<0)
    ws0=mpf('3.92932') if name!='4.04' else mpf('3.9264'); chk(name+' W(S)<=1',Wt(ws0)<=1,Wt(ws0))
    for q,b in wts.items(): chk(f'{name} W({q})<{b}',Wt(mpf(q))<mpf(b),Wt(mpf(q)))
    lamg=[G+mpf('.0142')*i/200 for i in range(201)]; m=min(diff(u,l) for l in lamg[::10]); chk(name+" u'>=-D (sampled)",m>=-D,m)
