"""
Independent numerical check of Lemma N (coset-convolution noise conversion).

Procedure tested (1D, per coordinate — the reduction uses spherical Sigma2 so it factorizes):
  sample v ~ continuous Gaussian of width^2 = Sv;
  sample f ~ D_{Z - v, sqrt(S2)}  (i.e. integer n with prob ∝ rho_{sqrt S2}(n - v));
  output z = v + f = n  in  Z.
Claim: the law of z is within statistical distance <= eps/(1-eps) of D_{Z, sqrt(Sv+S2)},
provided sqrt(S2) >= eta_eps(Z), with NO condition on Sv.  Here rho_S(x)=exp(-pi x^2 / S).

We compute the output pmf P(z) EXACTLY by quadrature over v (no Monte-Carlo noise) and compare
to the target discrete Gaussian T(z).  Reports: eps (smoothing), total variation TV, and the
pointwise |P/T - 1| on the bulk (where T is non-negligible) vs the predicted bound 2eps/(1-eps).
Run: python verify_lemmaN.py   (needs numpy, scipy)
"""
import numpy as np
from scipy import integrate

def rho(x, S): return np.exp(-np.pi * x * x / S)
def eta_eps(S2):                      # rho_{1/sqrt S2}(Z\0) = smoothing eps for width sqrt(S2)
    s = np.sqrt(S2); return 2 * sum(np.exp(-np.pi * s * s * n * n) for n in range(1, 80))

def check(Sv, S2):
    eps = eta_eps(S2)
    Dv = lambda v: sum(rho(n - v, S2) for n in range(-60, 61))   # rho_{sqrt S2}(Z - v)
    pvn = np.sqrt(Sv)                                            # int rho(v,Sv) dv
    def P(z):
        val, _ = integrate.quad(lambda v: rho(v, Sv) / pvn * rho(z - v, S2) / Dv(v),
                                -40, 40, limit=400, epsabs=1e-14)
        return val
    zs = range(-30, 31)
    Pr = {z: P(z) for z in zs}; Ps = sum(Pr.values()); Pn = {z: Pr[z] / Ps for z in zs}
    Tr = {z: rho(z, Sv + S2) for z in zs}; Ts = sum(Tr.values()); T = {z: Tr[z] / Ts for z in zs}
    bulk = [z for z in zs if T[z] > 1e-5]
    tv = 0.5 * sum(abs(Pn[z] - T[z]) for z in zs)
    maxb = max(abs(Pn[z] / T[z] - 1) for z in bulk)
    ok = tv <= eps / (1 - eps) + 1e-9 and maxb <= 2 * eps / (1 - eps) + 1e-9
    print(f"Sv={Sv:<5} S2={S2:<5} eps={eps:.1e}  TV={tv:.1e}  max|P/T-1|_bulk={maxb:.1e}"
          f"  (bound 2eps/(1-eps)={2*eps/(1-eps):.1e})  {'OK' if ok else 'FAIL'}")
    return ok

if __name__ == "__main__":
    allok = all(check(Sv, S2) for (Sv, S2) in
                [(1.5, 4.0), (6.0, 5.0), (0.3, 3.0), (0.01, 2.5)])
    print("ALL CHECKS PASSED" if allok else "SOME CHECK FAILED")
