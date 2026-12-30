"""Verification of the PROVEN result Nu <= 0.5500 R^{1/3} (paper.pdf, Lemmas 5 & 8).

Key estimate (Lemma 5, half-layer):  ∫_0^δ|θw| <= (δ²/2)||θ||_h||w''||_h + (1/2+σ0)δ²||θ'||_h||w'||_h
where σ0 = ||V||, (Vg)(s)=∫_s^1(1-t)g(t)dt.  Correction is charged entirely to the θ'w' pairing
as a Volterra bilinear form -> q̄ = 1/4 + σ0/2.  σ0 certified via T=VV*, kernel (1-max(s,u))^3/3.

This script independently confirms: (a) the exact traces of T, (b) σ0=√λ_max(T), (c) the
Schatten bound σ0<=(trT^4)^{1/8}, (d) estimate (3.2) holds numerically, (e) the final constant.
Run: python verify_volterra.py
"""
import numpy as np, math
from fractions import Fraction as Fr

# (a-c) operator T = VV*, kernel K(s,u)=(1-max(s,u))^3/3 on [0,1]
N=4000; x=(np.arange(N)+0.5)/N; h=1.0/N
Xi,Xj=np.meshgrid(x,x,indexing='ij')
M=((1-np.maximum(Xi,Xj))**3/3.0)*h
ev=np.linalg.eigvalsh((M+M.T)/2); lam=ev.max()
print("Operator T=VV*, kernel (1-max(s,u))^3/3:")
for k,c in [(1,Fr(1,12)),(2,Fr(1,252)),(3,Fr(1,4158)),(4,Fr(13,873180))]:
    v=(ev**k).sum(); print(f"  tr(T^{k}) = {v:.9e}  claim {c} = {float(c):.9e}  relerr {abs(v-float(c))/float(c):.1e}")
sig0=math.sqrt(lam)
print(f"  σ0 = √λ_max(T) = {sig0:.7f}  (ODE value 0.2492151)")
print(f"  Schatten bound (trT^4)^(1/8) = {(13/873180)**0.125:.7f} >= σ0 : {(13/873180)**0.125>=sig0}")
print(f"  Schatten norms (trT^k)^(1/2k) DECREASE: "
      f"{(1/252)**0.25:.5f} > {(1/4158)**(1/6):.5f} > {(13/873180)**0.125:.5f}  (consistent)")

# (d) estimate (3.2) numerically, symmetric class w'(L)=0
L=0.5; N2=4000; z=np.linspace(0,L,N2); dz=z[1]-z[0]; trap=np.trapezoid
nh=lambda f: math.sqrt(trap(f**2,z))
np.random.seed(1); worst=0
for _ in range(5000):
    m=np.random.randint(1,9)
    phi=sum(np.random.randn()*np.cos((j-0.5)*np.pi*z/L) for j in range(1,m+1)); wpp=np.gradient(phi,z); wp=phi
    w=np.concatenate([[0],np.cumsum((phi[1:]+phi[:-1])/2*dz)])
    th=sum(np.random.randn()*np.cos(j*np.pi*z/L)+np.random.randn()*np.sin((j+.3)*z) for j in range(0,m+1)); thp=np.gradient(th,z)
    d=np.random.uniform(0.03,0.5); idx=int(d/L*(N2-1))
    lhs=trap(np.abs(th[:idx+1]*w[:idx+1]),z[:idx+1])
    rhs=(d**2/2)*nh(th)*nh(wpp)+(0.5+sig0)*d**2*nh(thp)*nh(wp)
    worst=max(worst,lhs/rhs)
print(f"\n(d) estimate (3.2) worst ratio over 5000 random (δ,fields): {worst:.4f}  {'HOLDS' if worst<=1.0001 else 'FAILS'}")

# (e) final constant
q=0.25+sig0/2; nu=math.sqrt(2)/q; pref=(4/3)*nu**(-2/3)
print(f"(e) q̄=1/4+σ0/2={q:.5f}, ν={nu:.5f}, Nu <= {pref:.5f} R^1/3 = {pref**1.5:.5f} Ra^1/2")
print(f"    Fantuzzi 0.59988/0.46462  =>  improvement {(1-pref/0.59988)*100:.1f}% (R^1/3), {(1-pref**1.5/0.46462)*100:.1f}% (Ra^1/2)")
print(f"    (even one-line Hilbert-Schmidt σ0<=1/√12=0.28868 gives {(4/3)*(math.sqrt(2)/(0.25+0.5/math.sqrt(12)))**(-2/3):.4f} < 0.5999)")
