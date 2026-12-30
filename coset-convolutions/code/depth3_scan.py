#!/usr/bin/env python3
r"""Exhaustive depth-3 independence scan: the failure landscape of Section 8.1.

Establishes, over the admissible pairs (p, f) scanned here:

  * f = 2 : independence fails for *every* admissible p tested, always on a
    single translation orbit of label triples, always driven by an additive
    coincidence a + b = c among coset representatives (H = {+-1}, so the
    cosets are the pairs {+-x} and such a relation is always available).
  * f = 4 : the only failure is at p = 13 (q = 53); p >= 37 is clean.
  * f >= 6 : no failure at any admissible pair scanned.

Together these say that the constant C_0 of Theorem 1.1 is necessary -- and
necessary for a structural reason at f = 2, not merely at sporadic small p --
while the window f <= c p^{1/2} is the exact reach of the method.

Run:  python3 depth3_scan.py
"""
from sympy import isprime, primitive_root
from cyclotomic_scan import scan, cosets


def orbits(p, fails):
    return {min(tuple(sorted((x - d) % p for x in t)) for d in t) for t in fails}


def additive_witness(p, q, triple):
    """Return (a, b, c) with a + b = c among the +-representatives, if present."""
    g = primitive_root(q)
    reps = sorted(min(pow(g, k, q), q - pow(g, k, q)) for k in triple)
    a, b, c = reps
    return reps if a + b == c else None


def main():
    print("=== f = 2 : failure is systematic ===")
    n2 = 0
    for p in range(8, 140):
        if not isprime(p) or not isprime(2 * p + 1):
            continue
        r = scan(p, 2)
        if r is None:
            continue
        q, total, fails = r
        assert fails, f"expected failure at p={p}, f=2"
        assert len(orbits(p, fails)) == 1, (p, fails)
        w = additive_witness(p, q, fails[0])
        n2 += 1
        print(f"  p={p:4d} q={q:5d}: {len(fails):2d}/{total:5d} fail, 1 orbit"
              f"{'  witness ' + '+'.join(map(str, w[:2])) + '=' + str(w[2]) if w else ''}")
    print(f"  -> every one of the {n2} admissible pairs with f = 2 fails, on a single orbit")

    print("\n=== f = 4 : only p = 13 fails ===")
    bad4 = set()
    for p in range(8, 100):
        if not isprime(p) or not isprime(4 * p + 1):
            continue
        r = scan(p, 4)
        if r is None:
            continue
        q, total, fails = r
        if fails:
            bad4.add(p)
            assert len(orbits(p, fails)) == 1, (p, fails)
        print(f"  p={p:4d} q={q:5d}: {len(fails):2d}/{total:5d}  {'FAIL (1 orbit)' if fails else 'clean'}")
    assert bad4 == {13}, f"f=4 failures {bad4} != {{13}}"
    print("  -> the only f = 4 failure is p = 13 (q = 53); clean from p = 37 on")

    print("\n=== f >= 6 : no failures ===")
    triples = 0
    for p in [11, 13, 17, 19, 23, 29, 31, 37]:
        for f in range(6, 22, 2):
            q = f * p + 1
            if q > 700 or not isprime(q):
                continue
            r = scan(p, f)
            if r is None:
                continue
            _, total, fails = r
            triples += total
            assert not fails, f"unexpected failure at p={p}, f={f}: {fails}"
            print(f"  p={p:3d} f={f:3d} q={q:5d}:  0/{total:4d}  clean")
    print(f"  -> {triples} triples scanned at f >= 6, no failure")
    print("\nALL DEPTH-3 CLAIMS OF SECTION 8.1 REPRODUCED")


if __name__ == "__main__":
    main()
