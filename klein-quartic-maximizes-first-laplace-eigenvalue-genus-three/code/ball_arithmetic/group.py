def norm(m):
 m=tuple(int(i)%7 for i in m)
 return tuple(i*pow(next(j for j in m if j),-1,7)%7 for i in m)
def mul(g,h):
 a,b,c,d=g;e,f,i,j=h
 return norm((a*e+b*i,a*f+b*j,c*e+d*i,c*f+d*j))
I=(1,0,0,1)
A=(1,6,0,6);B=(1,0,0,6)
C=(0,1,1,0)
G=[I]
for g in G:
 for s in (A,B,C):
  h=mul(g,s)
  if h not in G:G.append(h)
def order(g):
 h=g;n=1
 while h!=I:n+=1;h=mul(h,g)
 return n
def sign(g):
 a,b,c,d=g;return 1 if (a*d-b*c)%7 in [1,2,4] else -1
def perm(g):
 a,b,c,d=g
 for i in range(8):
  u,v=((a*i+b)%7,(c*i+d)%7) if i<7 else (a,c)
  yield u*pow(v,-1,7)%7 if v else 7, [1,3,2,6,4,5].index((v or u)**2*pow((a*d-b*c)%7,-1,7)%7)%3
