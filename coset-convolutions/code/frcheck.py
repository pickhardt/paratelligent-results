#!/usr/bin/env python3
r"""Exact verification of Theorem 7.1, the grid-multinomial collapse.

For F_r(x) = sum_y mu12(y) (x - y)^{rf} in F_q[x], the theorem asserts

    F_r(x) = f^2 * T_r(x^f ; lam^{k1}, lam^{k2}),
    T_r(xi; e1, e2) = sum_{u+v+w=r} (rf)! / ((uf)! (vf)! (wf)!) xi^u e1^v e2^w,

the multinomial coefficients read modulo q.  This script checks the identity
at *every* x in F_q, for r = 1, 2, 3, on the pairs quoted in Section 9 and on
additional label pairs.

Run:  python3 frcheck.py
"""
from sympy import primitive_root
from cyclotomic_scan import cosets

PAIRS = [(23, 277), (37, 149), (61, 367), (101, 607)]
EXTRA = [(23, 277, 3, 7), (61, 367, 5, 19)]


def check(p, q, k1, k2, rmax=3):
    f = (q - 1) // p
    g = primitive_root(q)
    lam = pow(g, f, q)
    H = [pow(g, p * j, q) for j in range(f)]
    A1 = [pow(g, k1, q) * h % q for h in H]
    A2 = [pow(g, k2, q) * h % q for h in H]
    mu12 = [0] * q
    for a in A1:
        for b in A2:
            mu12[(a + b) % q] += 1
    fac = [1] * q
    for i in range(1, q):
        fac[i] = fac[i - 1] * i % q
    inv = lambda z: pow(z, q - 2, q)
    results = []
    for r in range(1, rmax + 1):
        if r * f >= q:
            break
        e1, e2 = pow(lam, k1, q), pow(lam, k2, q)
        coef = {}
        for u in range(r + 1):
            for v in range(r - u + 1):
                w = r - u - v
                coef[(u, v, w)] = fac[r * f] * inv(fac[u * f] * fac[v * f] % q * fac[w * f] % q) % q
        ok = True
        for x in range(q):
            lhs = 0
            for y in range(q):
                if mu12[y]:
                    lhs = (lhs + mu12[y] * pow((x - y) % q, r * f, q)) % q
            xi = pow(x, f, q)
            rhs = f * f * sum(c * pow(xi, u, q) * pow(e1, v, q) * pow(e2, w, q)
                              for (u, v, w), c in coef.items()) % q
            if lhs != rhs % q:
                ok = False
                break
        results.append((r, ok))
    return f, results


def main():
    for p, q in PAIRS:
        f, res = check(p, q, 0, 1)
        line = "  ".join(f"F_{r}: {'OK' if ok else 'FAIL'}" for r, ok in res)
        print(f"  p={p:4d} q={q:4d} f={f:3d} (k1,k2)=(0,1)   {line}")
        assert all(ok for _, ok in res)
    for p, q, k1, k2 in EXTRA:
        f, res = check(p, q, k1, k2, rmax=2)
        line = "  ".join(f"F_{r}: {'OK' if ok else 'FAIL'}" for r, ok in res)
        print(f"  p={p:4d} q={q:4d} f={f:3d} (k1,k2)=({k1},{k2})   {line}")
        assert all(ok for _, ok in res)
    print("\nTHEOREM 7.1 VERIFIED AT EVERY POINT OF F_q ON ALL PAIRS")


if __name__ == "__main__":
    main()
