"""Test the CORRECTED Lemma dens (with b/phi(b)) and Lemma large, as now stated."""
from math import gcd, prod
def primerange(a,b):
    for n in range(a,b):
        if n>1 and all(n%d for d in range(2,int(n**.5)+1)): yield n
def totient(n):
    r=n; m=n; d=2
    while d*d<=m:
        if m%d==0:
            while m%d==0: m//=d
            r-=r//d
        d+=1
    if m>1: r-=r//m
    return r

def t2(n):
    for m in range(1, n+1):
        if (m*(m+1)) % n == 0: return m

def td(a,b,d):           # Lemma cong: t_d = -(ab/d)^{-1} mod d
    M = (a*b)//d
    return (-pow(M, -1, d)) % d

def divisors(ps):
    ds=[1]
    for p in ps: ds += [d*p for d in ds]
    return sorted(ds)

def Gb(b, ps, lam):
    ds=[d for d in divisors(ps) if d>1]
    good=[]
    for al in range(1,b):
        if gcd(al,b)!=1: continue
        # t_d depends only on a mod d; use a=al as representative (gcd(al,b)=1)
        if all(lam*d <= td(al,b,d) <= (1-lam)*d for d in ds): good.append(al)
    return good

print(f"{'b':>12} {'r':>2} {'lam=2^-r-6':>12} {'|G|/phi':>8} {'bound':>8} {'b/phi':>6}  OK")
tests=[(3,5,7),(5,7,11),(3,5,7,11),(7,11,13),(11,13,17),(3,5,7,13)]
for ps in tests:
    b=prod(ps); r=len(ps)+1; lam=2.0**(-r-6)
    phi=int(totient(b)); bphi=b/phi
    G=Gb(b,ps,lam)
    dens=len(G)/phi
    bound=1-2**r*lam*bphi          # corrected Lemma dens
    print(f"{b:>12} {r:>2} {lam:>12.6f} {dens:>8.4f} {bound:>8.4f} {bphi:>6.3f}  {dens>=bound}")

print("\nLemma large: a prime, a mod b in G  =>  t_2(ab) >= lam*ab")
bad=0; tot=0
for ps in [(3,5,7),(5,7,11),(7,11,13)]:
    b=prod(ps); r=len(ps)+1; lam=2.0**(-r-6)
    G=set(Gb(b,ps,lam))
    for a in primerange(b, 40*b):
        if a%b in G:
            n=a*b; tot+=1
            if t2(n) < lam*n: bad+=1
            if tot>=250: break
    if tot>=250: break
print(f"  tested {tot} primes in good classes, violations: {bad}")
