"""Constants of Section 6 and a random test of the paired energy lemma (mpmath, no error bounds)."""
from mpmath import *
import random,cmath,math
mp.dps=25
tt=mpf('.35')
dg=exp(-tt/4)*quad(lambda r:2*r*exp(-tt*r*r)*tanh(pi*r),[0,1,3,8,15])
maj=lambda y:mpf('.00004465')*(mpf('3.161')+y)*exp(-mpf('5.095')*y);a=mpf('1.5285')
off=4*pi/(cosh(a)-1)*(maj(0)*(cosh(3*a)-cosh(a))+quad(lambda y:maj(y)*sinh(3*a+y),[0,1,3,8,20]))
def K(d):
    # s=d+v^2, cosh s-cosh d=2 sinh(d+v^2/2) sinh(v^2/2)
    g=lambda v:2*(d+v*v)*exp(-(d+v*v)**2/(4*tt))/sqrt(2*sinh(d+v*v/2)*(sinh(v*v/2)/(v*v) if v>1e-8 else mpf(.5)))
    return sqrt(2)*exp(-tt/4)/(4*pi*tt)**1.5*quad(g,[0,.5,1,2,3])
print('diag',dg,'off',off,'tot',dg+off)
for y in(0,.5,1,2,4): print(' K<=maj',y,nstr(K(mpf('3.057')+y),8),nstr(maj(mpf(y)),8))
m=1+3*exp(-mpf('3.838889')*tt)+4*exp(-mpf('5.35361')*tt)+2*exp(-mpf('8.24956')*tt);print('modes',m,'left',mpf('2.6209')-m,exp(-6*tt))
for dd,n0,D0,G0 in((3,.39,4e-12,2.1e-10),(4,.20,1e-11,6e-10),(2,.83,1e-11,6e-10)): print('halfwidth',sqrt(4*pi/dd)*(1e-10+1e4*D0+200*G0)/(n0-1e-9))
print('sys',2*acosh(1+sqrt(2)), 'inj r^2',tanh(acosh(1+sqrt(2))/2)**2,sqrt(2)-1)
aa=sqrt(sqrt(2)-1);p=aa/(1+sqrt(1-aa*aa));ta=mpf('.23')
print('p',p,'|w|max',sqrt((ta-p*p)/(1-ta*p*p)))
for y in(0,.08,.16,.24): print(' R',sqrt(mpf('.04')**2+((ta-p*p-(1-ta*p*p)*mpf(y)**2)/(2*p*(1-ta)))**2))
b0=acosh((1+sqrt(2))/sqrt(3));Ro=2*atanh(sqrt(ta));print('b0 t2',tanh(b0/2)**2,'2Ro',cosh(2*Ro),(1+sqrt(2))**2,b0+.15<Ro)
b=sqrt(2)-1;D=(1-p*p)/(2*b*p);ts=1/(D+sqrt(D*D-1));z=(p+1j*ts)/(1+1j*p*ts);print('mirror arg/pi*8',arg(z)*8/pi,'bds',1.4*sqrt((p*p+ts*ts)/(1+p*p*ts*ts)),(p+1.4*ts)/(1-1.4*p*ts))
print('area',quad(lambda r:quad(lambda v:4/(1-r*r*abs((p+1j*ts*v)/(1+1j*p*ts*v))**2)**2*96*r*ts*p*(1-p*p)*(1-(ts*v)**2)/(1+p*p*(ts*v)**2)**2,[0,1]),[0,1])/pi)
print('cauchy',1e6*56*57/.18*(.18/.65)**56/(1-2*.18/.65)); print('quad',4*mpf(10)**24*(mpf(5)/9)**160/(1-mpf(5)/9))
bb=tanh(mpf('.075'));C=1/(2*sqrt(pi)*bb*(1-bb*bb));de=sqrt(4*pi)*1e-11;dp=50*sqrt(2)*de;print('dq',(C+.535)*(dp+de)/(mpf('.062')-dp-de))
s=mpf('4.64e-7')/1.5;print('df',sqrt(4*s**4+6*s*s)+1e-7)
print('p cost',mpf('.725755')**2/3*(mpf('3.838889')+3*mpf('1.47128')))
print('direct',mpf('3.838889')*(2*.287/(1-.535*.04)+.287)/(1-.287*.0016),1.991/sqrt(3)*(1-.287*.0016))
# paired pointwise inequality test
def V(m,f,g): return -2*(m*f*g).real
worst=-1e9
random.seed(1)
def en(t,m,f): return ((1+t*t*abs(m)**2)*abs(f)**2+t*V(m,f,f))/(1-t*t*abs(m)**2)
for _ in range(400000):
    t=.01+.03*random.random();rnd=lambda R:cmath.rect(R*random.random()**.3,random.uniform(0,2*math.pi))
    m=rnd(.535);dl=rnd(3.424*t);n=-m+dl
    if abs(n)>.535: continue
    A=rnd(1);Bq=rnd(random.choice([.3,1,3]))
    w=(abs(m)**2+abs(n)**2)*abs(A)**2/2
    l=(en(t,m,A+t*Bq)+en(t,n,A-t*Bq))/2
    r=abs(A)**2+t*t*abs(Bq)**2+t*(V(m,A,A)+V(n,A,A))/2+t*t*(V(m,A,Bq)-V(n,A,Bq))+2*t*t*w+t**4*(27*w+8*abs(Bq)**2)
    worst=max(worst,(l-r)/t**4/(abs(A)**2+abs(Bq)**2))
print('paired ineq max (l-r)/t^4 (should be <=0):',worst)
# contraction numbers
k=mpf('.5482')*mpf('.033');R1=sqrt(2)*k*k/(1-k);t1=mpf('3.07')*(mpf('.0102283')+R1);k=mpf('.5482')*t1;print('radius',t1,mpf('3.07')*(mpf('.0102283')+sqrt(2)*k*k/(1-k)))
