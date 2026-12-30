"""Exact polynomial basis and integer scaling."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from math import comb,factorial,lcm
from functools import lru_cache

if not __debug__: raise RuntimeError('Enable assertions when running the verifier')
@lru_cache(None)
def basis(N):
    # F_i=F^1_{i+2} in Kravchuk, Mazac and Pal. Ascending order of powers.
    # p_a = product_{k=0}^{a-1} (lambda+k(k+1))
    polys=[[1]]
    for a in range(N):
        prev=polys[-1]
        polys.append([x+a*(a+1)*y for x,y in zip([0]+prev,prev+[0])])
    out=[]
    for i in range(N+1):
        row=[F(0)]*(N+1)
        for a in range(i+1):
            weight=0
            for b in range(i-a+1):
                c=i-a-b
                # (1-p)_b^2/((2-2p)_b b!)=(-1)^b*C(p-1,b)^2/C(2p-2,b)
                weight+=F((-1)**(a+b)*comb(1+a+c,c)*comb(i+1,b)**2,comb(2*i+2,b))
            weight/=factorial(a)**2
            for k,d in enumerate(polys[a]):row[k]+=weight*d
        assert row[i]==F((-1)**i,factorial(i)**2)
        out.append(row)
    return out

def integers(p):
    k=lcm(*(x.denominator for x in p))
    return [int(x*k) for x in p]

