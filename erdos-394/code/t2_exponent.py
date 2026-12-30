import sys
from math import log
N=int(sys.argv[1]) if len(sys.argv)>1 else 4_000_000
spf=list(range(N+1)); i=2
while i*i<=N:
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
    i+=1
cuts=[]; c=20000
while c<=N: cuts.append(c); c*=2
if cuts[-1]!=N: cuts.append(N)
S=0.0; Sc=0.0; H=0.0; ci=0; prev=None
print(f"{'x':>9} {'S/x^2':>9} {'Sc/x^2':>9} {'H/x^2':>9} {'c_S':>7} {'c_Sc':>7} {'c_H':>7} {'Sc/H':>7}")
for n in range(2,N+1):
    m=n; pk=[]
    while m>1:
        p=spf[m]; q=1
        while m%p==0: m//=p; q*=p
        pk.append(q)
    r=len(pk); best=1
    for mask in range(1,(1<<r)-1):
        a=1
        for i2 in range(r):
            if mask>>i2&1: a*=pk[i2]
        v=a*pow(a,-1,n//a)
        if v>best: best=v
    t=n-best
    S+=t; H+=n*2.0**(-r)
    if r>=2: Sc+=t                      # composite-omega part only: primes removed
    if ci<len(cuts) and n==cuts[ci]:
        x=n; rs=S/x**2; rc=Sc/x**2; rh=H/x**2
        line=f"{x:>9} {rs:>9.6f} {rc:>9.6f} {rh:>9.6f}"
        if prev:
            x0,a0,b0,c0=prev; L=log(log(x)/log(x0))
            line+=f" {-log(rs/a0)/L:>7.4f} {-log(rc/b0)/L:>7.4f} {-log(rh/c0)/L:>7.4f}"
        line+=f" {Sc/H:>7.4f}"
        print(line,flush=True); prev=(x,rs,rc,rh); ci+=1
print("\nc_Sc = exponent for sum over omega>=2 (primes stripped).  Heuristic -> 1/2.")
