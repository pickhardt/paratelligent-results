#!/usr/bin/env python3
r"""Exhaustive depth-4 independence scan (Section 8.1).

At depth s = 4 the 16 subset convolutions live in a space of dimension p+1,
so independence modulo the socle requires p >= 16; p = 17 is the first
admissible prime.  There:

    f = 6 (q = 103):  44 of the 560 label quadruples fail
    f = 8 (q = 137):   0 of the 560 fail

so the threshold in f moves upward with depth, consistent with f >~ 2^{s-1}.

Run:  python3 depth4_scan.py
"""
from cyclotomic_scan import scan

EXPECTED = {(17, 6): 44, (17, 8): 0}


def main():
    for (p, f), want in sorted(EXPECTED.items()):
        q, total, fails = scan(p, f, depth=4)
        print(f"  p={p} f={f} q={q}: {len(fails):3d} of {total} quadruples fail  (expected {want})")
        assert len(fails) == want, (p, f, len(fails), want)
        assert total == 560, total
    print("\nDEPTH-4 CLAIMS OF SECTION 8.1 REPRODUCED")


if __name__ == "__main__":
    main()
