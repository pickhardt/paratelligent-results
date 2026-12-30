"""Verification of the two-coset cyclotomic bound (Lemma 5.2, max half).

The proof of Lemma 5.2 needs a bound on

    max_n nu_{k3}(n),   nu_{k3}(n) = sum_m w(m) (m-n, k3-n),

where (a,b) = #{u in A_a : 1-u in A_b} is a cyclotomic number of index p.
Bounding this by (sum_m w(m)) * max_{a,b} (a,b) would need an intersection
bound for *two distinct* cosets, which Theorem 5.3 (Garcia-Voloch) does not
supply: it bounds |G cap (G + mu)| for a single subgroup, and the scaling
A_3 cap (A_3 + Delta) -> H cap (H + g^{-k_3} Delta) only works when the two
cosets coincide.

This script verifies the replacement argument, which uses Theorem 5.3 only in
its stated same-coset form:

  (I)   exact identity, for every b (the [b=0] corrections come from the
        excluded point u = 0, i.e. z = 1, which lies in A_b iff b = 0):
            sum_a (a,b)^2 = (f - [b=0]) - (f-1)[b=0]
                            + sum_{h in H, h != 1} |A_b cap (A_b + (h-1))|
  (II)  Theorem 5.3 numerically: max_{b, mu != 0} |A_b cap (A_b + mu)| <= 4 f^{2/3}
  (III) column bound:  sum_a (a,b)^2 <= f + 4 f^{5/3} <= 5 f^{5/3}   for every b
  (IV)  Cauchy-Schwarz consequence: max_n nu_{k3}(n) <= sqrt(E_2^w * max_b sum_a (a,b)^2),
        hence <= 4 sqrt(5) f^{4/3} whenever E_2^w <= 16 f.
  (V)   total mass:  sum_n nu_{k3}(n) <= f^2
  (VI)  the second moment routed through the max:
            sum_n nu_{k3}(n)^2 <= 4 sqrt(5) f^{10/3}    (Lemma 5.2)

All arithmetic is exact integer arithmetic.
"""

from sympy import isprime, primitive_root


def setup(p, f):
    q = f * p + 1
    g = primitive_root(q)
    ind = [None] * q                      # ind[x] = coset label of x in Z/p
    x = 1
    for e in range(q - 1):
        ind[x] = e % p
        x = (x * g) % q
    cosets = [[] for _ in range(p)]
    for y in range(1, q):
        cosets[ind[y]].append(y)
    return q, ind, cosets


def cyclotomic(p, q, ind):
    """cyc[a][b] = #{u in A_a : 1-u in A_b}."""
    cyc = [[0] * p for _ in range(p)]
    for u in range(1, q):
        z = (1 - u) % q
        if z:
            cyc[ind[u]][ind[z]] += 1
    return cyc


def diff_counts(q, coset):
    """cnt[mu] = |A cap (A + mu)| = #{(z,z') in A^2 : z - z' = mu}."""
    cnt = [0] * q
    for z in coset:
        for zp in coset:
            cnt[(z - zp) % q] += 1
    return cnt


def check(p, f, verbose=True, sample=40):
    q, ind, cosets = setup(p, f)
    cyc = cyclotomic(p, q, ind)
    H = cosets[0]
    gv_max = 0
    col_sq = [0] * p
    for b in range(p):
        col_sq[b] = sum(cyc[a][b] ** 2 for a in range(p))

    for b in range(p):
        cnt = diff_counts(q, cosets[b])
        gv_max = max(gv_max, max(cnt[1:]))
        # (I) exact identity
        z0 = 1 if b == 0 else 0          # z = 1 (i.e. u = 0) is excluded
        rhs = (f - z0) - (f - 1) * z0 + sum(cnt[(h - 1) % q] for h in H if h != 1)
        assert col_sq[b] == rhs, f"identity failed at p={p} f={f} b={b}: {col_sq[b]} != {rhs}"

    # (II) Garcia-Voloch, same-coset form
    assert gv_max <= 4 * f ** (2 / 3) + 1e-9, f"GV failed: {gv_max} > 4 f^(2/3) at p={p} f={f}"
    # (III) column bound
    bound_iii = f + 4 * f ** (5 / 3)
    worst_col = max(col_sq)
    assert worst_col <= bound_iii + 1e-9, f"column bound failed: {worst_col} > {bound_iii}"

    # (IV) the resulting max-nu bound.  nu_{k3}(n) = sum_a w[(a+n) mod p] * cyc[a][b]
    # with b = (k3-n) mod p, so for each n one matrix-vector product gives every k3.
    import numpy as np
    M = np.array(cyc, dtype=np.int64)
    worst_nu = 0
    worst_ratio = 0.0
    pairs = [(k1, k2) for k1 in range(p) for k2 in range(p) if k1 != k2]
    if len(pairs) > sample:
        step = len(pairs) // sample
        pairs = pairs[::step][:sample]
    worst_sm = 0.0
    for k1, k2 in pairs:
        w = np.array([cyc[(k1 - n) % p][(k2 - n) % p] for n in range(p)], dtype=np.int64)
        E2w = int(w @ w)
        NU = np.zeros((p, p), dtype=np.int64)       # NU[k3][n]
        for n in range(p):
            wn = np.roll(w, -n)              # wn[a] = w[(a+n) mod p]
            r = wn @ M                       # r[b] = nu_{k3}(n) for b = (k3-n) mod p
            for k3 in range(p):
                b = (k3 - n) % p
                NU[k3][n] = r[b]
                if k3 in (k1, k2):
                    continue
                nu = int(r[b])
                cs = (E2w * col_sq[b]) ** 0.5
                assert nu <= cs + 1e-9, f"Cauchy-Schwarz failed: {nu} > {cs}"
                worst_nu = max(worst_nu, nu)
                if E2w <= 16 * f:
                    worst_ratio = max(worst_ratio, nu / f ** (4 / 3))
        if E2w <= 16 * f:                     # the D-good regime the lemma assumes
            for k3 in range(p):
                if k3 in (k1, k2):
                    continue
                # (V) total mass
                assert int(NU[k3].sum()) <= f * f, \
                    f"mass bound failed at p={p} f={f} k3={k3}: {int(NU[k3].sum())} > {f*f}"
                # (VI) second moment via the max
                sm = int(NU[k3] @ NU[k3])
                bound_vi = 4 * 5 ** 0.5 * f ** (10 / 3)
                assert sm <= bound_vi + 1e-9, \
                    f"second moment failed at p={p} f={f} k3={k3}: {sm} > {bound_vi}"
                worst_sm = max(worst_sm, sm / f ** (10 / 3))

    if verbose:
        print(f"  p={p:4d} f={f:3d} q={q:6d} | "
              f"max|A_b cap (A_b+mu)|={gv_max:3d} (<= {4*f**(2/3):7.2f}) | "
              f"max_b sum_a (a,b)^2={worst_col:6d} (<= {bound_iii:9.2f}) | "
              f"max nu={worst_nu:5d} | nu/f^(4/3)={worst_ratio:6.3f} | "
              f"sum nu^2/f^(10/3)={worst_sm:6.3f}  (both <= {4*5**0.5:.3f})")
    return worst_ratio, worst_sm


def main():
    pairs = []
    for p in [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]:
        for f in range(2, 33, 2):
            q = f * p + 1
            if isprime(q) and q > 3:
                pairs.append((p, f))
    print(f"Checking {len(pairs)} prime pairs q = fp+1.\n")
    ratios, sms = [], []
    for p, f in pairs:
        r, sm = check(p, f)
        ratios.append(r)
        sms.append(sm)
    print(f"\nAll checks passed on {len(pairs)} pairs.")
    print(f"Worst observed  max_n nu_{{k3}}(n) / f^(4/3)   = {max(ratios):.4f}")
    print(f"Worst observed  sum_n nu_{{k3}}(n)^2 / f^(10/3) = {max(sms):.4f}")
    print(f"Proved bound    4*sqrt(5)                     = {4*5**0.5:.4f}")


if __name__ == "__main__":
    main()
