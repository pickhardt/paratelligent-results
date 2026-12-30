from group import *
from flint import *
ctx.prec=1024
j=acb(0,1)
t=arb.pi()/7
h=1/(1-4*t.sin()**2).sqrt();R=(h*h-1).sqrt()
p=h-R;q=h*t.cos()-((h*t.cos())**2-1).sqrt()
u=(q*t.sin()/R).asin()
def unit(t):return acb(t.cos(),t.sin())
def rep(g):
 m=acb_mat(8,8)
 for i,(r,k) in enumerate(perm(g)):m[r,i]=unit(2*arb.pi()*k/3)
 return m
def star(m):return m.conjugate().transpose()
def modes(N):
 for n in range(N+1):
  v=acb_mat([[unit(-2*t*n*k)] for k in range(7)]+[[0]])
  yield n,v,rep(B)*v
  if n%7==0:
   v=acb_mat([[0]]*7+[[1]])
   yield n,v,v
def radial(n,l,m):
 f=[acb(1)];a=b=acb(0)
 for k in range(1,m+1):
  a+=f[-1];b+=a
  f.append(-l*b/(k*(k+n)))
 return acb_poly(f)
