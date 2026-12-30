r"""Verification of the collision budget (Lemma 5.2) and the bounds it yields.

Three checks, all with exact integer arithmetic:

  (I)   COLLISION BUDGET, an exact identity:
            sum_b N(b) = (f-1)(f-2),
        where S(b) = sum_a (a,b)^2 and N(b) = S(b) - (f - [b=0]).
        Proof: for an off-diagonal collision pair (v,v') in A_b, the ratios
        r = v/v' and h = (1-v)/(1-v') lie in H\{1}, force r != h, and
        DETERMINE v' = (1-h)/(r-h) -- a bijection onto {(r,h) : r != h}.

  (II)  the resulting per-label second moment (Lemma 5.3):
            sum_n nu_{k3}(n)^2 <= 38 f^3,
        proved by Markov on (I): at most (f-1)(f-2)/f < f columns have
        N(b) >= f; off those columns S(b) < 2f, and on them the budget is
        spent wholesale.  Also nu_{k3}(k3) <= 4 f^{3/2}.

  (III) the Cauchy-Schwarz step in Lemma 5.7: for a in A_1 and u,v in H\{1},
            sum_c mu12(a+c(1-u)) mu12(a+c(1-v)) <= sum_y mu12(y)^2 = f E_2^w,
        because y := a+c(1-u) and a+c(1-v) = a + lambda(y-a) with
        lambda = (1-v)/(1-u) != 0, an affine bijection.  The old bound was
        (max_z mu12) * sum_y mu12 = 4 f^{1/2} * f^2, larger by ~f^{1/2}.
"""

import random
from sympy import isprime, nextprime, primitive_root
import numpy as np


def setup(p, f):
    q = f * p + 1
    g = primitive_root(q)
    ind = [0] * q
    x = 1
    for e in range(q - 1):
        ind[x] = e % p
        x = (x * g) % q
    cosets = [[] for _ in range(p)]
    for y in range(1, q):
        cosets[ind[y]].append(y)
    cyc = [[0] * p for _ in range(p)]
    for u in range(1, q):
        z = (1 - u) % q
        if z:
            cyc[ind[u]][ind[z]] += 1
    return q, ind, cosets, cyc


def check(p, f, rng):
    q, ind, cosets, cyc = setup(p, f)

    # ---- (I) the exact collision budget ----
    S = [sum(cyc[a][b] ** 2 for a in range(p)) for b in range(p)]
    N = [S[b] - (f - (1 if b == 0 else 0)) for b in range(p)]
    assert min(N) >= 0, f"N(b) negative at p={p} f={f}"
    assert sum(N) == (f - 1) * (f - 2), \
        f"budget failed at p={p} f={f}: {sum(N)} != {(f-1)*(f-2)}"
    bad = [b for b in range(p) if N[b] >= f]
    assert len(bad) < f, f"Markov failed at p={p} f={f}: |Bad|={len(bad)} >= f"

    # ---- pick a D-good, clean k2 ----
    k1, k2, mu, w = 0, None, None, None
    for cand in range(1, p):
        m = [0] * q
        for a in cosets[k1]:
            for b in cosets[cand]:
                m[(a + b) % q] += 1
        ww = [m[cosets[n][0]] for n in range(p)]
        if sum(v * v for v in ww) <= 16 * f and ww[k1] == 0 and ww[cand] == 0:
            k2, mu, w = cand, m, ww
            break
    if k2 is None:
        return None
    E2w = sum(v * v for v in w)

    # ---- (II) the per-label second moment ----
    M = np.array(cyc, dtype=np.int64)
    wv = np.array(w, dtype=np.int64)
    NU = np.zeros((p, p), dtype=np.int64)
    for n in range(p):
        r = np.roll(wv, -n) @ M
        for k3 in range(p):
            NU[k3][n] = r[(k3 - n) % p]
    worst_sm = worst_pt = 0.0
    for k3 in range(p):
        if k3 in (k1, k2):
            continue
        assert int(NU[k3].sum()) <= f * f, f"mass bound failed p={p} f={f} k3={k3}"
        sm = int(NU[k3] @ NU[k3])
        assert sm <= 38 * f ** 3 + 1e-9, \
            f"second moment failed p={p} f={f} k3={k3}: {sm} > {38*f**3}"
        worst_sm = max(worst_sm, sm / f ** 3)
        assert NU[k3][k3] <= 4 * f ** 1.5 + 1e-9, \
            f"moving singleton failed p={p} f={f} k3={k3}"
        worst_pt = max(worst_pt, NU[k3][k3] / f ** 1.5)

    # ---- (III) the Cauchy-Schwarz step of Lemma 5.7 ----
    H = cosets[0]
    cs_bound = f * E2w
    worst_T = 0
    for _ in range(120):
        a = rng.choice(cosets[k1])
        u, v = rng.choice(H), rng.choice(H)
        if u == 1 or v == 1:
            continue
        du, dv = (1 - u) % q, (1 - v) % q
        T = sum(mu[(a + c * du) % q] * mu[(a + c * dv) % q] for c in range(1, q))
        assert T <= cs_bound, f"CS step failed p={p} f={f}: {T} > {cs_bound}"
        worst_T = max(worst_T, T)

    old = 4 * f ** 0.5 * f ** 2
    print(f"{p:6d}{f:5d}{q:8d} | {sum(N):9d} == {(f-1)*(f-2):<9d} | {len(bad):5d} | "
          f"{worst_sm:8.4f} {worst_pt:8.4f} | {worst_T:7d} <= {cs_bound:<7d} "
          f"({old/max(cs_bound,1):5.1f}x old)")
    return worst_sm, worst_pt


def main():
    rng = random.Random(20260903)
    print("Lemma 5.2 (collision budget), Lemma 5.3 (second moment), "
          "Lemma 5.7 (Cauchy-Schwarz step)\n")
    print(f"{'p':>6}{'f':>5}{'q':>8} | {'sum_b N(b)':>9}    {'(f-1)(f-2)':<9} | "
          f"{'|Bad|':>5} | {'sum/f^3':>8} {'pt/f^1.5':>8} | {'max_T':>7}    "
          f"{'f*E_2^w':<7}")
    sms, pts = [], []
    for f in [6, 8, 10, 12, 14, 16, 18, 20]:
        p = nextprime(f * f)
        while not isprime(f * p + 1):
            p = nextprime(p)
        out = check(p, f, rng)
        if out:
            sms.append(out[0]); pts.append(out[1])
    print(f"\nAll checks passed.")
    print(f"worst sum_n nu^2 / f^3      = {max(sms):.4f}   (proved bound 38)")
    print(f"worst nu_{{k3}}(k3) / f^1.5   = {max(pts):.4f}   (proved bound 4)")


if __name__ == "__main__":
    main()
