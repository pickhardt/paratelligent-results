"""Certificates (exact) and scalar constants of Sections 2-5 (mpmath, no error bounds)."""
import json,sys
from fractions import Fraction as F
from math import comb,factorial
from mpmath import mp,mpf,quad,inf,exp,sqrt,pi,sinh,cosh,tanh,log,findroot,binomial,atanh,acosh,rf,matrix,eigsy
mp.dps=40
import os
B=os.path.join(os.path.dirname(os.path.abspath(__file__)),'')
def Fp(N):
    polys=[[F(1)]]
    for a in range(N):
        p=polys[-1]; polys.append([x+a*(a+1)*y for x,y in zip([F(0)]+p,p+[F(0)])])
    out=[]
    for i in range(N+1):
        r=[F(0)]*(N+1)
        for a in range(i+1):
            c=F((-1)**a*comb(i+1,a+1)**2,factorial(a)**2*comb(2*i+2,i-a))
            for k,v in enumerate(polys[a]): r[k]+=c*v
        out.append(r)
    return out
for nm in('variance','ball'):
    J=json.load(open(B+nm+'.json')); print(nm,{k:(v if not isinstance(v,list) else len(v)) for k,v in J.items()})
    Q=[F(x) for x in J['Q']];T=[F(x) for x in J['T']];n=len(Q);P=Fp(n-1)
    Q0=sum(q*p[0] for q,p in zip(Q,P))
    c=[-(1+F((-1)**i,2))*Q[i]-(-1)**i*T[i] for i in range(n)]
    print(' Q0',float(Q0),'min c',float(min(c)))
    print(' H0<',mp.mpf((-Q0/c[0]).numerator)/(-Q0/c[0]).denominator, 'var', float(6*(-Q0/c[0])-4))
    for j,a in((3,42),(5,2970)): print(' B',j,float(-Q0/c[j])**.5*a)
    G=F(J['gap'])
    # positivity by Bernstein subdivision
    def shift(co):
        p=[sum(q*pp[k] for q,pp in zip(co,P)) for k in range(n)]
        for i in range(n):
            for k in range(n-2,i-1,-1): p[k]+=G*p[k+1]
        return p
    for lab,co in(('Q',Q),('T',T)):
        b=shift(co);N=n-1;ber=[b[k]/comb(N,k) for k in range(n)]
        den=1
        import math
        for x in ber: den=den*x.denominator//math.gcd(den,x.denominator)
        st=[[int(x*den) for x in ber]];cnt=0;ok=True
        while st:
            s=st.pop()
            if min(s)>0: cnt+=1;continue
            if s[0]<=0 or s[-1]<=0 or cnt>5000: ok=False;break
            L=[s[0]];R=[s[-1]];t=s
            m=len(s)-1
            # integer de casteljau, scale 2^m
            L=[s[0]<<m];R=[s[-1]<<m];k=m
            while len(t)>1:
                t=[x+y for x,y in zip(t,t[1:])];k-=1
                L.append(t[0]<<k);R.append(t[-1]<<k)
            st+= [L,R[::-1]]
        print(' positivity',lab,ok,'pieces',cnt)
# systole
R=mpf('1.565724');tf=lambda x:x**2-mpf('1.1659')*x**4+mpf('.7675')*x**6-mpf('.33')*x**8+mpf('.07')*x**10
from mpmath import diff
dt=lambda x:2*x-4*mpf('1.1659')*x**3+6*mpf('.7675')*x**5-8*mpf('.33')*x**7+mpf('.7')*x**9
w=lambda x:cosh(R*x);m0=quad(w,[0,1]);m1=quad(lambda x:w(x)*tf(x),[0,1]);m2=quad(lambda x:w(x)*tf(x)**2,[0,1])
print('xi<',quad(lambda x:w(x)*dt(x)**2,[0,1])/R**2/(m2-m1**2/m0),'ell>',2*pi/sinh(R),'tanh2',tanh(2*pi/sinh(R)/4)**2)
# disk
def disk(V,A):
    r=mpf('.22');c=quad(lambda x:(1-x)**2*x,[0,r])/quad(lambda x:(1-x)**2*x*x,[0,r])
    I=quad(lambda x:1-c*x,[0,r]);Jw=quad(lambda x:(1-x)**2*(1-c*x),[0,r]);J2=quad(lambda x:(1-x)**2*(1-c*x)**2,[0,r])
    U0=(2*I-sqrt(V*(J2-I*I)))/Jw
    s=mpf('.3547');D=s/(1-s)-mpf(1)/9
    b=(2*D+sqrt(V*D*(1-D))-A*(s-mpf('.1')))/((s*s-mpf('.01'))/2)
    return Jw-J2,U0,b,b/(2*A)
print('disk old',disk(mpf('.00554'),mpf('1.6')));print('disk new',disk(mpf('.005526739'),mpf('1.60746')))
for V,rho in((.00554,2.74),(.005526739,2.71066)):
  for D in(2,4): print('jensen',D,sqrt(2*(D+1)*(2-sqrt(mpf(V)*(mpf(rho)*(D+1)**2/(2*D+1)-1)))**(-(D+2))))
def box(h):
    g,f=mpf('.104'),mpf('7.82');S=V=mpf('.714')*g*h/40;T=2*S;Y=mpf('.535')*f*h*h
    b=(Y+42*T+2016*S*S)/mpf('39.6');c=(4*Y+mpf('50.4')*b*S+168*V+4032*S*T)/mpf('79.2')
    e=(4*Y+mpf('15.84')*b*c+mpf('50.4')*b*V+mpf('67.2')*c*T+168*(1+b+c)*S+4032*T*V)/(396-168*S);return b,c,e
b,c,e=box(mpf('1.2'));print('box1',b,c,e);r=mpf('.16');print('rouche',r**5+b*r**3+c*r*r+e,(1-b-c-e)*r)
print('h',1/(mpf(4)/3-r/2),1/(mpf(5)/4-r**3/12))
b,c,e=box(mpf('.801'));d=1-b-c-e;a=d**mpf('.25');print('box2',b,c,e,b+c+e,'d',d,'a',a,b/a**2,c/a**3,e/a**5)
h=1/mpf('1.35');g,f=mpf('.104'),mpf('7.82');S=V=mpf('.714')*g*h/40;q=mpf('1.414214');T=q*S;Y=mpf('.535')*f*h*h
b=(Y+42*T+2016*S*S)/mpf('39.6');c=(2*Y+mpf('50.4')*b*S+168*V+4032*S*T)/mpf('79.2');e=(2*Y+mpf('15.84')*b*c+mpf('50.4')*b*V+mpf('67.2')*c*T+168*S+4032*T*V)/396
b2=(q*Y+84*T+2016*(S*S+V*V)+mpf('15.84')*c*c+mpf('16.8')*c*V+252*e*S)/mpf('79.2')
c2=(2*Y+mpf('50.4')*b2*S+168*V+4032*S*T)/mpf('79.2');e2=(2*Y+mpf('15.84')*b2*c2+mpf('50.4')*b2*V+mpf('67.2')*c2*T+168*S+4032*T*V)/396
print('box3 pass1',b,c,e,'imp',b2,c2,e2)
# symbolic N3,N5
import sympy as sp
x,B_,C_,D_,E_,s,t,u=sp.symbols('x b c d e sigma tau upsilon')
P=x**5+B_*x**3+C_*x**2+D_*x+E_;qq=s*x*x+t*x+u
SP=sp.expand(sp.Rational(3,8)*(sp.diff(P,x)**2-sp.Rational(6,5)*sp.diff(P,x,2)*P)+qq*P)
def jets(a0):
    J=[a0]
    for r in range(5):
        n=P*sp.diff(J[r],x)-(r+sp.Rational(1,2))*sp.diff(P,x)*J[r]
        if r: n-=sp.Rational(r*(r+1),2)*SP*J[r-1]
        J.append(sp.expand(n))
    return J
A=jets(sp.Integer(1));Bj=jets(x)
for j in(3,5):
    num=sp.expand(sum((-1)**r*sp.binomial(j+1,r)*sp.binomial(j+1,j-r)*A[r]*Bj[j-r] for r in range(j+1)))
    qn,rem=sp.div(sp.Poly(num,x),sp.Poly(sp.expand(P**((j+1)//2)),x))
    print('N',j,'rem',sp.simplify(rem.as_expr()),[sp.expand(z) for z in qn.all_coeffs()])
# periods
def ent(bb,cc,ee,Nn=20):
    M=[[mpf(0)]*2 for _ in range(4)]
    for j in(0,1):
        for n in range(1,Nn+1):
            for p in range(n+1):
                for q_ in range(n-p+1):
                    r_=n-p-q_;m=j+2*p+q_-r_;h_=m%4;tt=(m-h_)//4
                    def ris(a,k):
                        if k>=0:
                            z=mpf(1)
                            for i in range(k): z*=a+i
                            return z
                        return 1/ris(a+k,-k)
                    co=ris(mpf(3)/8-mpf(m)/4,n)/(factorial(p)*factorial(q_)*factorial(r_))*ris(mpf(h_)/4+mpf(1)/8,tt)/ris(mpf(h_)/4+mpf(5)/8,tt)
                    M[h_][j]+=abs(co)*bb**p*cc**q_*ee**r_
    uu=bb+cc+ee;tail=2*(mpf('1.87')*uu)**21/(1-mpf('1.87')*uu)
    return [[M[i][j]+tail*(3 if i==3 else 1) for j in(0,1)] for i in range(4)]
Sv=mpf(0);v=mpf(1);N=1024
for j in range(N):
    Sv+=v*(mpf(1)/(8*j+1)+mpf(1)/(8*j+3)); v*=((2*j+1)/mpf(2*j+2))**2
print('S in',Sv+N*v/(4*N+6),Sv+(N+mpf('.5'))*v/(4*N)*1)
Sm=mpf('1.4281253')
Ew=ent(mpf('.083'),mpf('.172'),mpf('.041'))
def gram(E):
    dl=lambda i,j:mpf(1 if i==j else 0)
    H=[Sm,Sm,-1/Sm,-1/(9*Sm)];Dd=[[dl(i,j)+E[i][j] for j in(0,1)] for i in range(4)]
    lo=[Sm*(1-E[j][j])**2-Dd[2][j]**2/Sm-Dd[3][j]**2/(9*Sm) for j in(0,1)]
    off=sum(abs(H[i])*Dd[i][0]*Dd[i][1] for i in range(4));return min(lo)-off,lo,off
print('gram>',gram(Ew))
def dets(E):
    dl=lambda i,j:mpf(1 if i==j else 0)
    Dd=[[dl(i,j)+E[i][j] for j in(0,1)] for i in range(4)]
    M=lambda i,j:Dd[i][0]*Dd[j][1]+Dd[i][1]*Dd[j][0]
    l=(1-E[0][0])*(1-E[1][1])-E[0][1]*E[1][0]
    lo=Sm**2*l*l-sum(M(i,2)**2+M(i,3)**2/9 for i in(0,1))
    H=[Sm,Sm]
    tr=sum(Sm*(Dd[0][j]**2+Dd[1][j]**2) for j in(0,1))
    return lo,tr,(tr-sqrt(tr*tr-4*lo))/2 if tr*tr>4*lo else 'c'
print('det route',dets(Ew))
Es=ent(mpf('.045'),mpf('.064'),mpf('.0135'))
l=(1-Es[0][0])*(1-Es[1][1])-Es[0][1]*Es[1][0]
adj=[[1+Es[1][1],Es[0][1]],[Es[1][0],1+Es[0][0]]]
Z=[[sum(Es[2+i][k]*adj[k][j] for k in(0,1))/l/(Sm*(1 if i==0 else 3)) for j in(0,1)] for i in(0,1)]
print('Z',Z,sqrt(sum(z*z for r in Z for z in r)))
print('disk k/t',1/sqrt(4*pi*(mpf('.41')-mpf('.41')**2+mpf('.41')**3/3)),'sqrt3pi',sqrt(3*pi))
# local
ga=mpf('.725755');tc=ga**2*mpf('1.47128')-2*ga*mpf('9.58014')/9;gain=-tc-(mpf('.595')+mpf('.00586')+mpf('.060015'))
Dc=mpf('.287')
me=mpf('3.841')*(mpf('.566')*2+mpf('.689')*mpf('3.6')+mpf('.37')*Dc/(1-Dc*mpf('.0016'))+Dc**2*(1+mpf('.37')*mpf('.0016'))/(1-Dc*mpf('.0016'))**2)
for Tt in('.032845','.04'):
    T2=mpf(Tt)**2;nl=mpf('19.7125')+me-mpf('2.981')**2*tc;print('local',Tt,tc,gain,me,nl,(gain-nl*T2)*(1-Dc*T2)/(1+mpf('.37')*T2))
