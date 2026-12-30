#!/usr/bin/env python3
"""Search for full depth-two geometric obstructions.

For q = m f + 1 prime, the depth-two full-column obstruction is

    binom(2f,f) = binom(3f,f) = ... = binom((m-1)f,f)  (mod q).

This is stronger than the adjacent obstruction checked by
verify_adjacent_coindex_pattern.py.  Known small hits occur at coindices
m = 3, 4, and 6; no admissible prime coindex m >= 5 is expected.
"""

from __future__ import annotations

import argparse
from math import comb

import sympy as sp


def is_full_geometric(m: int, f: int) -> bool:
    q = m * f + 1
    if not sp.isprime(q):
        return False
    values = [comb(s * f, f) % q for s in range(2, m)]
    return bool(values) and all(value == values[0] for value in values)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-m", type=int, default=80)
    parser.add_argument("--max-f", type=int, default=500)
    parser.add_argument("--require-even-f", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()

    hits: list[tuple[int, int, int]] = []
    bad_prime_coindex_hits: list[tuple[int, int, int]] = []

    for m in range(3, args.max_m + 1):
        for f in range(1, args.max_f + 1):
            if args.require_even_f and f % 2:
                continue
            if is_full_geometric(m, f):
                q = m * f + 1
                hit = (m, f, q)
                hits.append(hit)
                if sp.isprime(m) and m >= 5:
                    bad_prime_coindex_hits.append(hit)

    print(f"checked m <= {args.max_m}, f <= {args.max_f}")
    print(f"full-geometric hits: {len(hits)}")
    by_m: dict[int, int] = {}
    for m, _f, _q in hits:
        by_m[m] = by_m.get(m, 0) + 1
    if by_m:
        summary = ", ".join(f"m={m}: {count}" for m, count in sorted(by_m.items()))
        print(f"hits by coindex: {summary}")
    if args.verbose:
        for m, f, q in hits:
            print(f"  m={m}, f={f}, q={q}")

    if bad_prime_coindex_hits:
        print("unexpected admissible prime-coindex hits:")
        for m, f, q in bad_prime_coindex_hits:
            print(f"  m={m}, f={f}, q={q}")
        raise SystemExit(1)

    print("no full-geometric hits with prime coindex m >= 5")


if __name__ == "__main__":
    main()
