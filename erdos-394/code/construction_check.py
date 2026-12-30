"""CONSTRUCTION.  n = a*b,  a prime,  b squarefree with r-1 prime factors.
Claim: the set G_b of residues alpha mod b with
   t_2(ab) >= 2^{-r-1} * ab   for EVERY prime a = alpha (mod b)
has |G_b| >= phi(b)/2, and membership depends only on alpha (not on a).
Verify both claims directly."""
import math
from itertools import combinations

def divisors(pk):
    ds=[1]
    for p in pk: ds=[d*e for d in ds for e in (1,p)]
    return sorted(ds)

def t2(n, pk_all):
    r=len(pk_all); best=1
    for mask in range(1,(1<<r)-1):
        a=1
        for i in range(r):
            if mask>>i&1: a*=pk_all[i]
        v=a*pow(a,-1,n//a)
        if v>best: best=v
    return n-best

def good_residues(bp, lam):
    """bp = list of primes of b.  Return set of alpha mod b passing all d|b tests."""
    b=1
    for p in bp: b*=p
    r=len(bp)+1
    good=[]
    for alpha in range(1,b):
        if math.gcd(alpha,b)!=1: continue
        ok=True
        for d in divisors(bp):
            if d==1: continue
            M=(alpha*(b//d))%d              # (a*b/d) mod d, as a function of alpha
            if math.gcd(M,d)!=1: ok=False; break
            t=(-pow(M,-1,d))%d
            if not (lam*d <= t <= (1-lam)*d): ok=False; break
        if ok: good.append(alpha)
    return good, b

def phi(bp):
    v=1
    for p in bp: v*=(p-1)
    return v

print(f"{'b primes':>18} {'r':>2} {'phi(b)':>8} {'|G_b|':>7} {'|G|/phi':>8} {'>=1/2?':>7}"
      f" {'primes tested':>14} {'all t2>=2^-(r+1) n':>19}")
tests=[[3,5],[3,7],[5,7],[3,5,7],[3,5,11],[5,7,11],[3,7,11],[3,5,7,11],[3,5,7,13]]
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
PR=primes_upto(200000)

for bp in tests:
    r=len(bp)+1; lam=2.0**(-r-1)
    G,b=good_residues(bp,lam)
    ph=phi(bp)
    # now test actual primes a in good classes
    tested=0; allok=True
    for alpha in G[:6]:
        cnt=0
        for a in PR:
            if a<=max(bp) or a%b!=alpha: continue
            n=a*b; pk=sorted(bp+[a])
            if t2(n,pk) < lam*n: allok=False
            cnt+=1; tested+=1
            if cnt>=8: break
    print(f"{str(bp):>18} {r:>2} {ph:>8} {len(G):>7} {len(G)/ph:>8.3f} "
          f"{'YES' if len(G)>=ph/2 else 'NO':>7} {tested:>14} {str(allok):>19}")
