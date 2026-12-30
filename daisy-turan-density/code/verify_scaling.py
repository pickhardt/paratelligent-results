"""Does the density of F(l) scale like 1/r or like 1/r^2 ?

The point of this file is to measure the density at the parameters the density
theorem actually uses, m = 2r^2, rather than at a fixed small m.  At fixed small
m the safety condition is nearly free (there are few outside vertices) and the
density is inflated; m = 2r^2 is the regime where the union bound of Theorem 5.1
is binding, and it is the size needed for the blow-up of Corollary 5.2.

Exhaustive enumeration is impossible there (C(128,8) ~ 10^12 at r = 8), so the
density is estimated by uniform sampling of r-sets.  The cap is spot-checked on
sampled parents at the same time.
"""
import random
import sys
from math import comb, log, sqrt

from isokernel import favourable, is_safe, odd_prime_in_range


def sample_density(r, n_samples=4000, n_parent_checks=4000, seed=3):
    d, m = r - 1, 2 * r * r
    q = odd_prime_in_range(2 * r, 4 * r)
    rng = random.Random(seed * 1000 + r)
    phi = [[rng.randrange(q) for _ in range(d)] for _ in range(m)]
    c = [rng.randrange(q) for _ in range(m)]
    V = list(range(m))

    n_fav = n_sel = 0
    selected = set()
    for _ in range(n_samples):
        S = tuple(sorted(rng.sample(V, r)))
        if favourable(S, phi, c, d, q) is None:
            continue
        n_fav += 1
        if is_safe(S, m, phi, c, d, q):
            n_sel += 1
            selected.add(S)

    # Spot-check the cap on random parents.  A parent is only informative if at
    # least one of its facets has been resolved, so we grow parents from the
    # selected sets we already have.
    worst = 0
    pool = list(selected)
    for _ in range(n_parent_checks):
        if not pool:
            break
        S = rng.choice(pool)
        x = rng.choice([v for v in V if v not in S])
        T = tuple(sorted(set(S) | {x}))
        cnt = 0
        for y in T:
            facet = tuple(z for z in T if z != y)
            if facet in selected:
                cnt += 1
                continue
            if favourable(facet, phi, c, d, q) is not None and \
               is_safe(facet, m, phi, c, d, q):
                cnt += 1
                selected.add(facet)
        worst = max(worst, cnt)
        if cnt > 2:
            print(f"  *** CAP VIOLATED at r={r}: parent {T} carries {cnt} facets")
            sys.exit(1)

    p_fav = n_fav / n_samples
    p_sel = n_sel / n_samples
    se = sqrt(max(p_sel, 1e-9) * (1 - p_sel) / n_samples)
    return dict(r=r, q=q, m=m, p_fav=p_fav, p_sel=p_sel, se=se, worst=worst)


if __name__ == "__main__":
    rs = [int(a) for a in sys.argv[1:]] or [3, 4, 5, 6, 7, 8]
    print("m = 2r^2 throughout; density estimated from 4000 sampled r-sets.")
    print(f"{'r':>3} {'q':>4} {'m':>5} {'|fav|/C':>9} {'1/(8q)':>8} "
          f"{'|F|/C':>9} {'+-':>7} {'x r':>7} {'x r^2':>8} {'r^-2 sqrt(log r)':>17} {'cap':>4}")
    for r in rs:
        d = sample_density(r)
        print(f"{d['r']:>3} {d['q']:>4} {d['m']:>5} {d['p_fav']:>9.4f} "
              f"{1/(8*d['q']):>8.4f} {d['p_sel']:>9.4f} {d['se']:>7.4f} "
              f"{d['p_sel']*d['r']:>7.4f} {d['p_sel']*d['r']**2:>8.4f} "
              f"{d['r']**-2 * sqrt(log(d['r'])):>17.4f} {d['worst']:>4}")
        sys.stdout.flush()
