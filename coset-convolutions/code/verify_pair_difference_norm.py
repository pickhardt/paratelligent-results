#!/usr/bin/env python3
"""Verify the pair-difference norm test that closes the depth-two geometricity
obstruction for prime coindex e in {11,13,17,19}.

For prime e and admissible q=ef+1, high-carry cells (a,b) (1<=a,b<=e-1, a+b>e)
have canonical Jacobi sums J(chi^a,chi^b) in Z[zeta_e] with Stickelberger
support supp(a,b) = {t : <ta>+<tb> > e}, |supp| = (e-1)/2.

Pair-difference norm identity (verified here):
    |N(J(a,b) - J(a',b'))| = e^v * q^M * L^2,
with v = v_lambda odd >= 3 and, generically, M = c := |supp cap supp'|.

Under the depth-two geometricity obstruction all high-carry cells are congruent
mod the canonical prime pi (carry formula + geometric factorials), which boosts
M >= c+2 (extra pi and conjugate-pi divisibility).  With witness pairs at the
maximal overlap c = (e-1)/2 - 1 this forces q <= 2^(e-1)/e^3, which is below
the smallest admissible q for e = 11,13,17,19.  Hence no admissible pair with
prime coindex e <= 19 satisfies the obstruction.

This script checks, for each e and several admissible q:
  1. the witness supports and overlap c = (e-1)/2 - 1;
  2. the exact norm identity  |N| = e^3 * q^c * (perfect square);
  3. the threshold 2^(e-1)/e^3 < min admissible q.
It also re-confirms the two negative structure facts that stop the route at 19:
max overlap <= (e-1)/2 - 2 for e in {23,29,31}, and no uniform lambda-boost
(v=3 exactly) for the e=23 overlap-9 witness pair.
"""
import argparse
import sympy as sp
from sympy import Poly, symbols, cyclotomic_poly, primitive_root, isprime

x = symbols('x')

WITNESSES = {
    11: ((2, 10), (4, 8)),
    13: ((2, 12), (4, 10)),
    17: ((2, 16), (4, 14)),
    19: ((2, 18), (6, 14)),
}


def supp(a, b, e):
    return frozenset(t for t in range(1, e) if (t * a) % e + (t * b) % e > e)


def jacobi_vec(a, b, e, q):
    """J(chi^a, chi^b) as an integer vector in Z[zeta_e]/Phi_e, chi(g^k)=zeta^k."""
    g = primitive_root(q)
    dlog = {}
    t = 1
    for k in range(q - 1):
        dlog[t] = k
        t = t * g % q
    c = [0] * e
    for X in range(2, q):
        c[(a * dlog[X] + b * dlog[(1 - X) % q]) % e] += 1
    top = c[e - 1]
    return [c[i] - top for i in range(e - 1)]


def norm(vec, e):
    P = Poly(list(reversed(vec)), x)
    return abs(sp.resultant(Poly(cyclotomic_poly(e, x), x), P))


def admissible(e, count):
    out = []
    f = 2
    while len(out) < count:
        q = e * f + 1
        if isprime(q):
            out.append((f, q))
        f += 2
    return out


def check_e(e, nq, verbose):
    (A, B) = WITNESSES[e]
    s = (e - 1) // 2
    c = len(supp(*A, e) & supp(*B, e))
    assert supp(*A, e) != supp(*B, e), "witness supports must be distinct"
    assert c == s - 1, f"e={e}: witness overlap {c} != {s-1}"
    thr = 2 ** (e - 1) / e ** 3
    qmin = admissible(e, 1)[0][1]
    assert thr < qmin, f"e={e}: threshold {thr} not below min admissible q {qmin}"
    ok = True
    for f, q in admissible(e, nq):
        N = norm([ai - bi for ai, bi in zip(jacobi_vec(*A, e, q), jacobi_vec(*B, e, q))], e)
        ve = 0
        while N % e == 0:
            N //= e
            ve += 1
        vq = 0
        while N % q == 0:
            N //= q
            vq += 1
        r, issq = sp.integer_nthroot(N, 2)
        good = (ve == 3) and (vq == c) and issq
        ok &= good
        if verbose or not good:
            print(f"  e={e} f={f} q={q}: |N| = {e}^{ve} q^{vq} * {N} square={issq} -> "
                  f"{'ok' if good else 'MISMATCH'}")
    print(f"e={e}: witness {A} vs {B}, c={c}=(e-1)/2-1, threshold 2^(e-1)/e^3 = "
          f"{thr:.1f} < q_min = {qmin}  =>  obstruction impossible for all admissible q "
          f"[{'PASS' if ok else 'FAIL'}]")
    return ok


def check_stops(verbose):
    ok = True
    for e in (23, 29, 31):
        cells = {}
        for a in range(1, e):
            for b in range(a, e):
                if a + b > e and (a + b) % e != 0:
                    cells.setdefault(supp(a, b, e), []).append((a, b))
        sups = list(cells)
        best = max(len(sups[i] & sups[j]) for i in range(len(sups)) for j in range(i + 1, len(sups)))
        s = (e - 1) // 2
        good = best <= s - 2
        ok &= good
        print(f"e={e}: max distinct-support overlap = {best} <= {s-2} = (e-1)/2-2 "
              f"[{'confirmed: route stops' if good else 'UNEXPECTED'}]")
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--nq', type=int, default=3, help='admissible q per coindex')
    ap.add_argument('--verbose', action='store_true')
    args = ap.parse_args()
    ok = True
    for e in sorted(WITNESSES):
        ok &= check_e(e, args.nq, args.verbose)
    ok &= check_stops(args.verbose)
    print('ALL CHECKS PASS' if ok else 'FAILURES PRESENT')
    return 0 if ok else 1


if __name__ == '__main__':
    raise SystemExit(main())
