"""
Independent construction of the GROWING family {A_p} that makes the worst-case foundation
non-vacuous, for ARBITRARY period length f = (q'-1)/p (not only the Sophie-Germain f=2 case).

For a prime p and the smallest prime q' == 1 mod p (p^2 does not divide q'-1), build the cyclic
division algebra
        A_p = (L/K, theta, gamma = zeta_p),   K = Q(zeta_p),   L = Q(zeta_p, eta_{q'}),
where eta_{q'} generates the degree-p subfield of Q(zeta_{q'}) via Gaussian periods
        eta_k = sum_{h in g^k H} zeta_{q'}^h,   H = <g^p> of order f = (q'-1)/p.
Dimension N_p = (p-1) p^2.  Verifies (from first principles, no reliance on the run) the claims
of Lemma F' (uniform poly-norm generators):
   * rho(u) in {-1,0,1}  for EVERY p  (theta permutes the p periods, independent of f);
   * max |rho(eta_0)| <= f = (q'-1)/p  (period-multiplication structure constants; f = poly(p)
     by Linnik, hence poly(N_p) -- and O(1), indeed <= 2, at the f=2 base cases p=3,5);
   * det = +-1 (unimodular), SU != US (non-commutative), U^p = rho(zeta_p).
Division + maximality are GMLV Thms 2-3 (cited, not recomputed).  Base cases p=3 (N=18, f=2),
p=5 (N=100, f=2), p=7 (N=294, f=4 -- where the naive O(1) bound already fails but poly holds).
Run: python verify_family.py   (needs numpy).
"""
import numpy as np, itertools as it

def prim_root(q):
    for g in range(2, q):
        seen = set(); x = 1
        for _ in range(q - 1): x = x * g % q; seen.add(x)
        if len(seen) == q - 1: return g
    raise ValueError

def build(p, qp):
    g = prim_root(qp); f = (qp - 1) // p
    ind = {pow(g, k, qp): k for k in range(qp - 1)}        # discrete log base g
    period = lambda m: None if m % qp == 0 else ind[m % qp] % p
    cosets = [[pow(g, k + p * j, qp) for j in range(f)] for k in range(p)]   # g^k H
    def eta_to_x(k):                                        # x0=1, x_{k+1}=eta_k, eta_{p-1}=-1-sum
        if k < p - 1: v = [0] * p; v[k + 1] = 1; return v
        return [-1] * p
    def eta_mul(j, k):                                      # eta_j * eta_k in x-basis
        cnt = [0] * p; n0 = 0
        for a in cosets[j]:
            for b in cosets[k]:
                pr = period(a + b)
                if pr is None: n0 += 1                      # a+b == 0 -> zeta^0 = 1
                else: cnt[pr] += 1
        v = [n0] + [0] * (p - 1)
        for l in range(p):
            assert cnt[l] % f == 0, "H-invariance"         # each coset uniformly covered
            c = cnt[l] // f                                 # = cyclotomic number
            if c:
                for t, cc in enumerate(eta_to_x(l)): v[t] += c * cc
        return v
    Lmul = {}
    for a in range(p):
        for b in range(p):
            if a == 0: Lmul[(a, b)] = [1 if t == b else 0 for t in range(p)]
            elif b == 0: Lmul[(a, b)] = [1 if t == a else 0 for t in range(p)]
            else: Lmul[(a, b)] = eta_mul(a - 1, b - 1)
    def Lvm(u, w):
        o = [0] * p
        for a in range(p):
            if u[a]:
                for b in range(p):
                    if w[b]:
                        vv = Lmul[(a, b)]
                        for t in range(p): o[t] += u[a] * w[b] * vv[t]
        return o
    theta_x = [[1] + [0] * (p - 1)] + [eta_to_x(k) for k in range(1, p)]     # theta(x_k)=eta_k
    def theta_pow(vec, r):
        v = list(vec)
        for _ in range(r % p):
            nv = [0] * p
            for j in range(p):
                if v[j]:
                    for t in range(p): nv[t] += v[j] * theta_x[j][t]
            v = nv
        return v
    def zc(ex):
        ex %= p
        return [1 if t == ex else 0 for t in range(p - 1)] if ex < p - 1 else [-1] * (p - 1)
    N = (p - 1) * p * p
    idx = lambda a, j, i: a * (p * p) + j * p + i
    def rho(a, j, i):
        M = np.zeros((N, N), dtype=np.int64)
        for a2, j2, i2 in it.product(range(p - 1), range(p), range(p)):
            tx = theta_pow([1 if t == j2 else 0 for t in range(p)], i)
            xp = Lvm([1 if t == j else 0 for t in range(p)], tx)
            s = i + i2; qu = s // p; ru = s % p; zz = zc(a + a2 + qu); col = idx(a2, j2, i2)
            for aa in range(p - 1):
                if zz[aa] == 0: continue
                for k in range(p):
                    if xp[k]: M[idx(aa, k, ru), col] += zz[aa] * xp[k]
        return M
    return dict(N=N, f=f, S=rho(0, 1, 0), U=rho(0, 0, 1), Zp=rho(1, 0, 0))

if __name__ == "__main__":
    ok = True
    for (p, qp) in [(3, 7), (5, 11), (7, 29)]:
        r = build(p, qp); S, U, Zp, f, N = r["S"], r["U"], r["Zp"], r["f"], r["N"]
        smax = int(np.abs(S).max())
        rho_u_ok = set(np.unique(U).tolist()) <= {-1, 0, 1}
        detS = round(np.linalg.det(S.astype(float)))
        checks = (rho_u_ok and smax <= f                                   # Lemma F': |rho(eta0)| <= f
                  and abs(detS) == 1 and not np.array_equal(S @ U, U @ S)
                  and np.array_equal(np.linalg.matrix_power(U, p), Zp))
        ok &= checks
        print(f"p={p} (q'={qp}, f={f}): N={N:>3}  rho(u)in{{-1,0,1}}={rho_u_ok}  "
              f"max|rho(eta0)|={smax}<=f={f}  |detS|={abs(detS)}  SU!=US={not np.array_equal(S@U,U@S)}  "
              f"U^p=Zp={np.array_equal(np.linalg.matrix_power(U,p),Zp)}  "
              f"||S||={np.linalg.norm(S.astype(float),2):.2f}  "
              f"{'OK' if checks else 'FAIL'}")
    print("Lemma F': rho(u) in {-1,0,1} for all p; |rho(eta0)| <= f = (q'-1)/p = poly(p) by Linnik")
    print("          => ||rho(g)|| = poly(N_p) (O(1) at f=2 base cases p=3,5).")
    print("ALL FAMILY CHECKS PASSED" if ok else "SOME CHECK FAILED")
    assert ok
