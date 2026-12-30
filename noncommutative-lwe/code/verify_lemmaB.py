"""
Independent check of Lemma B (the Υ_α -> fixed-spherical CLWE bridge)'s core numeric claims:
  (F5) Gamma(2,1) survival Pr[y>T] = (1+T)e^{-T}  (the tail-truncation good event);
  (Step 4) for centered Gaussians with s0^2 I <= C <= sigma^2 I, the pointwise density ratio
           sup_x psi_C(x)/psi_sigma(x) = (sigma^{2N}/det C)^{1/2} <= (sigma^2/s0^2)^{N/2},
           attained at x=0 (C^{-1} - sigma^{-2} I is PSD);
  (Step 6) with s0^2 = mNB/eps, the composed ratio C_m = (1 + B/s0^2)^{mN/2} <= 1+eps  (eps in (0,1]).
Run: python verify_lemmaB.py   (needs numpy)
"""
import numpy as np

def check_gamma_tail(seed=0):
    rng = np.random.default_rng(seed); y = rng.gamma(2.0, 1.0, size=4_000_000); ok = True
    for T in (3.0, 6.0, 9.0):
        f, mc = (1 + T) * np.exp(-T), float(np.mean(y > T))
        ok &= abs(f - mc) < 5e-4
        print(f"  Gamma(2,1) Pr[y>{T}]: formula={f:.3e}  MC={mc:.3e}")
    return ok

def check_ratio_bound(N=18, s0=5.0, sig=7.0, trials=2000, seed=1):
    rng = np.random.default_rng(seed); ok = True
    for _ in range(trials):
        Q, _ = np.linalg.qr(rng.standard_normal((N, N)))
        C = Q @ np.diag(rng.uniform(s0**2, sig**2, size=N)) @ Q.T   # s0^2 I <= C <= sig^2 I
        sup_ratio = np.sqrt(sig**(2 * N) / np.linalg.det(C))         # value at x=0
        bound = (sig**2 / s0**2)**(N / 2)
        psd = np.all(np.linalg.eigvalsh(np.linalg.inv(C) - sig**-2 * np.eye(N)) >= -1e-9)
        ok &= sup_ratio <= bound + 1e-6 and psd
    print(f"  {trials} random C in [s0^2 I, sig^2 I]: "
          f"sup-ratio <= (sig^2/s0^2)^(N/2) and x=0 is sup: {ok}")
    return ok

def check_composed_loss():
    ok = True
    for (m, N, B, eps) in [(10, 18, 2.0, 0.5), (100, 18, 5.0, 0.1),
                           (50, 18, 1.0, 1.0), (1000, 36, 3.0, 0.05)]:
        s0sq = m * N * B / eps
        Cm = (1 + B / s0sq)**(m * N / 2)
        hold = Cm <= 1 + eps + 1e-12
        ok &= hold
        print(f"  m={m},N={N},B={B},eps={eps}: C_m={Cm:.6f} <= 1+eps={1+eps}  "
              f"{'OK' if hold else 'FAIL'}")
    return ok

if __name__ == "__main__":
    print("(F5) Gamma tail:");      a = check_gamma_tail()
    print("(Step 4) ratio bound:"); b = check_ratio_bound()
    print("(Step 6) composed loss:"); c = check_composed_loss()
    print("ALL LEMMA-B CORE CHECKS", "PASSED" if (a and b and c) else "FAILED")
    assert a and b and c
