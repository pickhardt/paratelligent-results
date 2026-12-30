"""ROUTE 6: minimal eigenvalue of the continued Gram kernel vs depth x.
Kernel: B_x(tau,tau') = sum_p (log p)^2 / ((p^{1+x+i tau}-1)(p^{1+x-i tau'}-1)).
Hybrid: p <= P exact; p > P via sum_{m,m'<=MM} Ppp_{>P}((m+m')(1+x) + i(m tau - m' tau')).
Ppp(s) = sum_n mu(n) n (zeta'/zeta)'(ns) (n <= NN); Ppp_{>P} = Ppp - sum_{p<=P}(log p)^2 p^{-s}.
Grid: tau_j uniform on [-3,3], trapezoid weights -> Hermitian matrix; report eigenvalues."""
import numpy as np
from sympy import mobius, primerange
from mpmath import mp, mpf, mpc, zeta, log as mlog

mp.dps = 20
P = 200; MM = 8; NN = 16
PRIMES = list(primerange(2, P+1))
LOGP = {p: mlog(p) for p in PRIMES}
MU = {n: int(mobius(n)) for n in range(1, NN+1)}

def zpzp(s):
    z0 = zeta(s); z1 = zeta(s,1,1); z2 = zeta(s,1,2)
    return (z2*z0 - z1*z1)/(z0*z0)

CACHE = {}
def Ppp_tail(s):
    key = (mp.nstr(s.real, 12), mp.nstr(s.imag, 12))
    if key in CACHE: return CACHE[key]
    tot = mpc(0)
    for n in range(1, NN+1):
        if MU[n] == 0: continue
        tot += MU[n]*n*zpzp(n*s)
    for p in PRIMES:
        tot -= LOGP[p]**2 * mpc(p)**(-s)
    CACHE[key] = tot
    return tot

def kernel(x, tau, taup):
    # exact small primes
    tot = mpc(0)
    for p in PRIMES:
        a = mpc(p)**(1+x+1j*tau) - 1
        b = mpc(p)**(1+x-1j*taup) - 1
        tot += LOGP[p]**2/(a*b)
    # tail via P'' expansion
    for m in range(1, MM+1):
        for mp_ in range(1, MM+1):
            s = (m+mp_)*(1+x) + 1j*(m*tau - mp_*taup)
            tot += Ppp_tail(mpc(s))
    return tot

TAUS = np.array([-2.8,-2.3,-1.8,-1.3,-0.8,-0.3,0.3,0.8,1.3,1.8,2.3,2.8])
print(f"grid {len(TAUS)} points on [-3,3]; P={P}, MM={MM}, NN={NN}")
print(f"{'x':>7} {'lam_1':>13} {'lam_2':>13} {'lam_3':>13} {'lam_max':>13} {'PSD?':>6}")
for x in [-0.40, -0.52, -0.56, -0.60, -0.64, -0.68, -0.72, -0.74]:
    n = len(TAUS)
    M = np.zeros((n,n), dtype=complex)
    for i in range(n):
        for j in range(i, n):
            v = kernel(mpf(str(x)), mpf(str(TAUS[i])), mpf(str(TAUS[j])))
            M[i,j] = complex(v)
            M[j,i] = np.conj(M[i,j])
    ev = np.linalg.eigvalsh(M)
    print(f"{x:>7} {ev[0]:>13.5f} {ev[1]:>13.5f} {ev[2]:>13.5f} {ev[-1]:>13.5f} {'YES' if ev[0] > -1e-9 else 'NO':>6}", flush=True)
