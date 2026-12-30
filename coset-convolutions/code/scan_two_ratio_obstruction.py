#!/usr/bin/env python3
"""Scan the two-ratio depth-two obstruction.

For q = e f + 1 prime, define block products

    B_r = prod_{i=1}^f ((r-1)f+i)      for r = 2,3,4

and ratios

    R_1 = B_3 / B_2,      R_2 = B_4 / B_3.

The first-adjacent equality is R_1 = 1.  The depth-two adjacent obstruction is
the two-ratio condition R_1 = R_2 = 1.
"""

from __future__ import annotations

import argparse
from collections import Counter

import sympy as sp


def block_products(f: int, q: int) -> tuple[int, int, int]:
    b2 = b3 = b4 = 1
    for n in range(f + 1, 2 * f + 1):
        b2 = (b2 * n) % q
    for n in range(2 * f + 1, 3 * f + 1):
        b3 = (b3 * n) % q
    for n in range(3 * f + 1, 4 * f + 1):
        b4 = (b4 * n) % q
    return b2, b3, b4


def coindex_six_criterion(f: int, q: int) -> bool:
    return pow(2, 2 * f, q) == 1


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-e", type=int, default=300)
    parser.add_argument("--max-f", type=int, default=3000)
    parser.add_argument("--prime-only", action="store_true")
    parser.add_argument("--composite-only", action="store_true")
    parser.add_argument("--detail-limit", type=int, default=60)
    args = parser.parse_args()

    if args.prime_only and args.composite_only:
        raise SystemExit("--prime-only and --composite-only are mutually exclusive")

    checked = 0
    r1_hits: list[tuple[int, int, int, int, int]] = []
    r2_hits: list[tuple[int, int, int, int, int]] = []
    both_hits: list[tuple[int, int, int, int, int]] = []
    r1_only: list[tuple[int, int, int, int, int]] = []
    r2_only: list[tuple[int, int, int, int, int]] = []
    bad_both: list[tuple[int, int, int, int, int]] = []
    counts_r1: Counter[int] = Counter()
    counts_r2: Counter[int] = Counter()
    counts_both: Counter[int] = Counter()

    for e in range(5, args.max_e + 1):
        is_prime_e = sp.isprime(e)
        if args.prime_only and not is_prime_e:
            continue
        if args.composite_only and is_prime_e:
            continue
        for f in range(2, args.max_f + 1, 2):
            q = e * f + 1
            if not sp.isprime(q):
                continue
            checked += 1
            b2, b3, b4 = block_products(f, q)
            hit1 = b2 == b3
            hit2 = b3 == b4
            row = (e, f, q, b2, b3)
            if hit1:
                r1_hits.append(row)
                counts_r1[e] += 1
            if hit2:
                r2_hits.append((e, f, q, b3, b4))
                counts_r2[e] += 1
            if hit1 and hit2:
                both_hits.append(row)
                counts_both[e] += 1
                if e != 6 or not coindex_six_criterion(f, q):
                    bad_both.append(row)
            elif hit1:
                r1_only.append(row)
            elif hit2:
                r2_only.append((e, f, q, b3, b4))

    print(
        f"checked candidates={checked}, e<= {args.max_e}, f<= {args.max_f}, "
        f"prime_only={args.prime_only}, composite_only={args.composite_only}"
    )
    print(f"R1 hits: {len(r1_hits)} by e {dict(sorted(counts_r1.items()))}")
    print(f"R2 hits: {len(r2_hits)} by e {dict(sorted(counts_r2.items()))}")
    print(f"R1-only hits: {len(r1_only)}")
    print(f"R2-only hits: {len(r2_only)}")
    print(f"two-ratio hits: {len(both_hits)} by e {dict(sorted(counts_both.items()))}")
    if bad_both:
        print("unexpected two-ratio hits:")
        for e, f, q, b2, b3 in bad_both[: args.detail_limit]:
            print(f"  e={e}, f={f}, q={q}, B={b2}")
        raise SystemExit(1)

    for label, rows in (
        ("sample R1-only", r1_only),
        ("sample R2-only", r2_only),
        ("sample two-ratio", both_hits),
    ):
        print(label + ":")
        for e, f, q, left, right in rows[: args.detail_limit]:
            print(f"  e={e}, f={f}, q={q}, value={left}")
        if len(rows) > args.detail_limit:
            print(f"  ... ({len(rows)} total)")


if __name__ == "__main__":
    main()
