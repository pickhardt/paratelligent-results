from base import *
def bounds(l,coeff):
 assert q<arb('.301') and u<arb('.075') and R<2 and p<q
 r=arb('.301');S=[arb(0)]*3;err=arb(0)
 for (n,v,w),a in zip(modes(68),coeff):
  f=radial(n,l,50)
  assert max(abs(b) for b in f.coeffs())<100
  for i,b in enumerate(f.coeffs()):
   for k in range(3): S[k]+=6*abs(a)*abs(b)*(2*i+n)**k*r**(2*i+n-k)
  H=acb_poly([i*(i+n)*b for i,b in enumerate(f.coeffs())][1:])*acb_poly([1,-2,1])+l*f
  err+=6*abs(a)*sum(abs(b)*r**(n+2*i) for i,b in enumerate(H.coeffs()))
 print('bounds',*[a.str(6) for a in S],err.str(6))
 assert all(a<b for a,b in zip(S,[50,120,900])) and err<arb('1e-40')
 assert len(G)==336 and all(sign(g)==-1 for g in [A,B,C])
 assert [order(mul(x,y)) for x,y in [(A,B),(B,C),(A,C)]]==[7,2,3]
 assert all(mul(g,g)==I for g in [A,B,C])
 assert all(rep(g).nrows()==8 for g in [A,B,C])
