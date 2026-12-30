r"""Numerical verification of the unconditional Lemma X (clean-choice route).

Chain being verified, for k1 fixed and k2 chosen D-good and *clean*
(w(k1) = w(k2) = 0):

  (0) cleanness <=> (k2-k1) mod p not in D_minus := ind-set of (H-H)\{0},
      and |D_minus| <= f-1  (one condition, since -1 in H makes D_minus
      symmetric);
  (1) exact identity, per k3:
        sum_{n in T13} f*w13(n)*nu_{k3}(n)^2
          = sum_{(a,c) in A1 x A3} sum_{u,v in H} mu12(a+c(1-u)) mu12(a+c(1-v));
  (2) S1 := sum over a in A1, c in Fq^*, u,v in H of the mu*mu product
      has zero u=1 / v=1 strata (cleanness) and satisfies
        S1 <= Wmax * f^5 <= 4 f^{11/2}   (Wmax := max_n w(n) <= 4 sqrt(f));
  (3) X_full := sum_{k3 != k1,k2} sum_{n in T13 u T23} nu^2
        <= S1/f + S2/f  <= 32 f^4,
      and X (the Lemma-X quantity, restricted to k3 notin B, n in bad) <= X_full.
"""
import sympy as sp
from sympy import primitive_root
from collections import Counter

def build(p, q):
    f = (q - 1) // p
    g = primitive_root(q)
    H = [pow(g, p * j, q) for j in range(f)]
    ind = {}
    for m in range(p):
        gm = pow(g, m, q)
        for h in H:
            ind[gm * h % q] = m
    A = lambda k: [pow(g, k, q) * h % q for h in H]
    return f, g, H, ind, A

def measure(p, q, k1):
    f, g, H, ind, A = build(p, q)
    A1 = A(k1)

    # (0) D_minus and cleanness
    Dm = set()
    for h1 in H:
        for h2 in H:
            if h1 != h2:
                Dm.add(ind[(h1 - h2) % q])
    assert len(Dm) <= f - 1, (len(Dm), f)

    def profile(k2):
        m12 = Counter()
        for a in A1:
            for b in A(k2):
                x = (a + b) % q
                if x:
                    m12[x] += 1
        w = Counter()
        for x, c in m12.items():
            w[ind[x]] = c
        return m12, w

    # verify cleanness criterion against ground truth on all k2
    for k2 in range(p):
        if k2 == k1:
            continue
        _, w = profile(k2)
        pred = ((k2 - k1) % p) not in Dm and ((k1 - k2) % p) not in Dm
        truth = (w[k1] == 0 and w[k2] == 0)
        assert pred == truth, (k2, pred, truth, w[k1], w[k2])

    # pick smallest k2 that is D-good (E2 <= 16f) and clean
    k2 = None
    for cand in range(p):
        if cand == k1 or ((cand - k1) % p) in Dm or ((k1 - cand) % p) in Dm:
            continue
        _, w = profile(cand)
        if sum(v * v for v in w.values()) <= 16 * f:
            k2 = cand
            break
    assert k2 is not None
    m12, w = profile(k2)
    E2 = sum(v * v for v in w.values())
    Wmax = max(w.values())
    assert Wmax * Wmax <= E2 <= 16 * f
    A2 = A(k2)

    mu = lambda z: m12.get(z % q, 0)

    # (1) exact identity per k3, and X_full
    X_full = 0.0
    S1_id = 0  # sum over k3 of the (a,c,u,v) sum with c in A(k3)
    for k3 in range(p):
        if k3 in (k1, k2):
            continue
        A3 = A(k3)
        A3s = set(A3)
        nu = {}
        for n in range(p):
            x = pow(g, n, q)
            s = 0
            for y, cnt in m12.items():
                if (x - y) % q in A3s:
                    s += cnt
            nu[n] = s
        # supports: this loop counts, per coset n, ALL pairs (a,c) with
        # a+c in A_n, i.e. w13[n] == f * (true per-point w13(n))
        w13 = Counter()
        for a in A1:
            for c in A3:
                x = (a + c) % q
                if x:
                    w13[ind[x]] += 1
        assert all(v % f == 0 for v in w13.values())
        w23 = Counter()
        for b in A2:
            for c in A3:
                x = (b + c) % q
                if x:
                    w23[ind[x]] += 1
        assert all(v % f == 0 for v in w23.values())
        T13 = set(w13)
        T23 = set(w23)

        lhs = sum(w13[n] * nu[n] ** 2 for n in T13)  # = f * sum w13(n) nu^2
        rhs = 0
        for a in A1:
            for c in A3:
                x = a + c
                inner_u = [mu(x - c * u) for u in H]
                su = sum(inner_u)
                rhs += su * su
        assert lhs == rhs, (k3, lhs, rhs)
        S1_id += rhs

        X_full += sum(nu[n] ** 2 for n in (T13 | T23))

    # (2) S1 over ALL c in Fq^* (= sum over k3 including k1,k2 of the above)
    S1 = 0
    u1_stratum = 0
    for a in A1:
        for c in range(1, q):
            x = a + c
            vals = [mu(x - c * u) for u in H]
            s = sum(vals)
            S1 += s * s
            u1_stratum += mu(a) * s  # u=1 slice weight
    assert u1_stratum == 0  # cleanness kills it
    assert S1_id <= S1
    bound2 = Wmax * f ** 5
    assert S1 <= bound2, (S1, bound2)

    # S2 (witness from A2 side)
    S2 = 0
    for b in A2:
        for c in range(1, q):
            x = b + c
            vals = [mu(x - c * u) for u in H]
            s = sum(vals)
            S2 += s * s
    assert S2 <= bound2

    # (3) final chain
    lemX = 32 * f ** 4
    ok = X_full <= (S1 + S2) / f <= 32 * f ** 4
    print(f"p={p} f={f} q={q} k1={k1} k2={k2} |Dm|={len(Dm)} "
          f"E2={E2}({16*f}) Wmax={Wmax}({4*f**0.5:.1f}) | "
          f"X_full={X_full:.0f} (S1+S2)/f={(S1+S2)/f:.0f} "
          f"WmaxF5/f*2={2*bound2/f:.0f} 32f^4={lemX:.0f} | "
          f"X_full/f^3={X_full/f**3:.2f} chain_ok={ok}")
    assert ok

for (p, q) in [(23, 277), (37, 149), (61, 367), (101, 607), (151, 907)]:
    measure(p, q, 0)
print("ALL CHECKS PASSED")
