"""Exact checks on the safe isotropic kernel construction.

  (A) Lemma 4.1 (favourable count) by complete enumeration of all labellings
      of a single r-set.
  (B) Lemma 4.3 (danger fraction = q^{-2}) by complete enumeration of all
      outside labels (phi_x, c_x) for three favourable S at each parameter pair.
  (C) Theorem 3.2 (Isotropy Cap) exhaustively over every (r+1)-set, at the
      parameters the density theorem actually uses: m = 2r^2.
    (D) Theorem 6.3 (degree-e cap) exhaustively, including the fact that the
      cap e is attained for e = 3.
"""
import itertools
import sys
from math import comb, prod

from isokernel import (favourable, form_vanishes_on_relations, is_safe,
                       odd_prime_in_range)


def build(m, r, q, phi, c, e=2):
    """The family F_e(l): all e-favourable, e-safe r-sets."""
    d = r - 1
    fav = [S for S in itertools.combinations(range(m), r)
           if favourable(S, phi, c, d, q, e) is not None]
    F = {S for S in fav if is_safe(S, m, phi, c, d, q, e)}
    return fav, F


def facet_histogram(m, r, F):
    """Distribution of the number of selected facets over all (r+1)-sets."""
    hist = {}
    for T in itertools.combinations(range(m), r + 1):
        cnt = sum(1 for x in T if tuple(y for y in T if y != x) in F)
        hist[cnt] = hist.get(cnt, 0) + 1
    return hist


# ---------------------------------------------------------------- (A)

def exact_favourable_count(d, q):
    r = d + 1
    n = 0
    for phis in itertools.product(itertools.product(range(q), repeat=d), repeat=r):
        phi = [list(p) for p in phis]
        for cs in itertools.product(range(q), repeat=r):
            if favourable(tuple(range(r)), phi, list(cs), d, q) is not None:
                n += 1
    pred = (q - 1) ** d * prod(q ** d - q ** i for i in range(d)) * (q ** d - 1)
    ok = (n == pred)
    print(f"  d={d} q={q}:  enumerated {n:>9}   formula {pred:>9}   "
          f"{'MATCH' if ok else '*** MISMATCH ***'}")
    return ok


# ---------------------------------------------------------------- (B)

def exact_danger_fraction(r, q, n_favourable=3, seed=7):
    """For sampled favourable S, enumerate ALL outside labels and count danger."""
    import random
    d = r - 1
    rng = random.Random(seed)
    bad = tot = 0
    found = 0
    while found < n_favourable:
        phi = [[rng.randrange(q) for _ in range(d)] for _ in range(r)]
        c = [rng.randrange(q) for _ in range(r)]
        if favourable(tuple(range(r)), phi, c, d, q) is None:
            continue
        found += 1
        for px in itertools.product(range(q), repeat=d):
            for cx in range(q):
                if form_vanishes_on_relations(tuple(range(r + 1)),
                                              phi + [list(px)], c + [cx], d, q):
                    bad += 1
                tot += 1
    ok = abs(bad / tot - q ** -2) < 1e-12
    print(f"  r={r} q={q}:  {bad}/{tot} = {bad/tot:.8f}   claim q^-2 = {q**-2:.8f}   "
          f"{'EXACT' if ok else '*** MISMATCH ***'}")
    return ok


# ---------------------------------------------------------------- (C)

def exhaustive_cap(r, trials=2, seed=1):
    """m = 2r^2, q the least odd prime in (2r, 4r].  Every (r+1)-set checked."""
    import random
    d, m = r - 1, 2 * r * r
    q = odd_prime_in_range(2 * r, 4 * r)
    rng = random.Random(seed)
    tot = comb(m, r)
    print(f"  r={r} q={q} m={m}:  C(m,r)={tot}, parents={comb(m, r+1)}")
    ok = True
    for t in range(trials):
        phi = [[rng.randrange(q) for _ in range(d)] for _ in range(m)]
        c = [rng.randrange(q) for _ in range(m)]
        fav, F = build(m, r, q, phi, c)
        hist = facet_histogram(m, r, F)
        worst = max(hist)
        good = worst <= 2
        ok &= good
        print(f"    trial {t}: |fav|/C={len(fav)/tot:.5f}  |F|/C={len(F)/tot:.5f}  "
              f"(claim >= 1/(64r) = {1/(64*r):.5f})  max facets={worst}  "
              f"{'OK' if good else '*** CAP VIOLATED ***'}  dist={dict(sorted(hist.items()))}")
    return ok


# ---------------------------------------------------------------- (D)

def degree_e_cap(m, r, q, e, trials=2, seed=11):
    import random
    d = r - 1
    rng = random.Random(seed)
    tot = comb(m, r)
    ok = True
    for t in range(trials):
        phi = [[rng.randrange(q) for _ in range(d)] for _ in range(m)]
        c = [rng.randrange(q) for _ in range(m)]
        fav, F = build(m, r, q, phi, c, e)
        hist = facet_histogram(m, r, F)
        worst = max(hist)
        good = worst <= e
        ok &= good
        print(f"  e={e} r={r} q={q} m={m}: |F|/C={len(F)/tot:.4f}  max facets={worst} "
              f"(cap {e}{', ATTAINED' if worst == e else ''})  "
              f"{'OK' if good else '*** CAP EXCEEDED ***'}  dist={dict(sorted(hist.items()))}")
    return ok


if __name__ == "__main__":
    allok = True
    print("=== (A) favourable count, Lemma 4.1: complete enumeration of all labellings")
    for d, q in [(1, 3), (1, 5), (1, 7), (1, 11), (2, 3)]:
        allok &= exact_favourable_count(d, q)

    print("\n=== (B) danger fraction, Lemma 4.3: all outside labels for three favourable S")
    allok &= exact_danger_fraction(3, 7)
    allok &= exact_danger_fraction(4, 11)
    allok &= exact_danger_fraction(5, 11)

    print("\n=== (C) Isotropy Cap, Theorem 3.2: every (r+1)-set, at m = 2r^2")
    allok &= exhaustive_cap(3)
    allok &= exhaustive_cap(4)

    print("\n=== (D) degree-e cap, Theorem 6.3: every (r+1)-set")
    allok &= degree_e_cap(m=14, r=3, q=7, e=2)
    allok &= degree_e_cap(m=14, r=3, q=7, e=3)
    allok &= degree_e_cap(m=14, r=3, q=11, e=3)
    allok &= degree_e_cap(m=14, r=3, q=11, e=4)
    allok &= degree_e_cap(m=12, r=4, q=11, e=3)

    print("\nALL CHECKS PASSED" if allok else "\n*** SOMETHING FAILED ***")
    sys.exit(0 if allok else 1)
