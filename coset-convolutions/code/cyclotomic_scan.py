#!/usr/bin/env python3
r"""Shared machinery for the exhaustive depth-$s$ independence scans.

Setting (Section 1 of the paper).  For odd primes $p$ and $q = fp+1$, let
$g$ be a primitive root of $\F_q$, $H = \langle g^p\rangle$ the subgroup of
order $f$, and $A_k = g^k H$ the cosets.  Given labels $k_1,\dots,k_s$, form
the $2^s$ subset convolutions

    mu_S = *_{i in S} 1_{A_{k_i}}          (S subset of {1,...,s}),

with mu_empty = delta_0 (the convolution identity), as elements of the group
algebra F_q[F_q,+].  The triple is a *success* iff these $2^s$ vectors are
linearly independent modulo the socle, i.e. iff

    rank_{F_q} { mu_S : S } u { all-ones }  =  2^s + 1.

Two structural remarks used by the drivers:

  * Every mu_S with S nonempty is H-invariant on F_q^*, so all $2^s$ vectors
    lie in the (p+1)-dimensional span of {1_{A_k}}_k u {delta_0}.  Modulo the
    socle that leaves dimension p, so independence forces p >= 2^s.  This is
    why the scans start at p >= 2^s and not lower: below that the failure is
    a dimension count, not a cyclotomic phenomenon.
  * Independence is invariant under simultaneous translation of the labels,
    so the scans fix k_1 = 0 and range over the C(p-1, s-1) remaining
    unordered label sets.
"""
import itertools
from sympy import primitive_root, isprime


def cosets(p, f):
    """Return q, lambda, and the list of coset indicator vectors A_0..A_{p-1}."""
    q = f * p + 1
    g = primitive_root(q)
    H = [pow(g, p * j, q) for j in range(f)]
    ind = []
    for k in range(p):
        v = [0] * q
        gk = pow(g, k, q)
        for h in H:
            v[(gk * h) % q] = 1
        ind.append(v)
    return q, pow(g, f, q), ind


def convolve(a, b, q):
    out = [0] * q
    for y in range(q):
        ay = a[y]
        if ay:
            for x in range(q):
                if b[x]:
                    out[(x + y) % q] = (out[(x + y) % q] + ay * b[x]) % q
    return out


def rank_mod(rows, q):
    rows = [r[:] for r in rows]
    m, n, r = len(rows), len(rows[0]), 0
    for c in range(n):
        piv = next((i for i in range(r, m) if rows[i][c] % q), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], q - 2, q)
        rows[r] = [v * inv % q for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] % q:
                t = rows[i][c]
                rows[i] = [(a - t * b) % q for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == m:
            break
    return r


def is_independent(q, ind, labels):
    """True iff the 2^s subset convolutions are independent modulo the socle."""
    s = len(labels)
    vecs = []
    for r in range(s + 1):
        for S in itertools.combinations(range(s), r):
            v = [0] * q
            v[0] = 1                       # mu_empty = delta_0
            for i in S:
                v = convolve(v, ind[labels[i]], q)
            vecs.append(v)
    return rank_mod(vecs + [[1] * q], q) == 2 ** s + 1


def scan(p, f, depth=3):
    """Exhaustive scan over label sets with k_1 = 0.  Returns (q, total, failures)."""
    if not (isprime(p) and isprime(f * p + 1)):
        return None
    if p < 2 ** depth:                     # dimension obstruction, see module docstring
        return None
    q, _, ind = cosets(p, f)
    fails, total = [], 0
    for rest in itertools.combinations(range(1, p), depth - 1):
        labels = (0,) + rest
        total += 1
        if not is_independent(q, ind, labels):
            fails.append(labels)
    return q, total, fails
