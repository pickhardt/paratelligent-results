"""
Depth search/certification for path-product independence.

The depth extension of Reduction A needs the 2^L ordered subset-products

    prod_i G_i^{x_i},  x in {0,1}^L

to be linearly independent in the algebra. Since the left-regular
representation is injective, it is enough to check the coordinate vectors of
these algebra elements, not flattened N x N matrices. For a left-regular
matrix rho(g), the coordinate vector of g is rho(g) applied to the identity
basis vector.

This script certifies the full-rank tuples found by search and can run a
seeded random search for larger p. It is computational evidence and a
certificate generator; the theorem still needs an algebraic proof.

Run from this directory:

    python3 verify_depth_search.py
    python3 verify_depth_search.py --include-p11
    python3 verify_depth_search.py --include-p13
    python3 verify_depth_search.py --search-p7
"""
import argparse
import itertools as it
import random

import numpy as np

import verify_instance
import verify_family


def _build_with_rho(p, qp):
    """Return verify_family.build(p, qp)'s dict, plus the internal `rho`.

    This script was written against a build() that exposed rho via an option; the current
    verify_family.build() returns only (N, f, S, U, Zp) and keeps rho local. Recover it the
    same way verify_depth.py does: re-exec the module source with the return line widened.
    """
    src = open("verify_family.py").read().split("if __name__")[0]
    old = "return dict(N=N, f=f, S=rho(0, 1, 0), U=rho(0, 0, 1), Zp=rho(1, 0, 0))"
    new = "return dict(N=N, f=f, S=rho(0, 1, 0), U=rho(0, 0, 1), Zp=rho(1, 0, 0), rho=rho)"
    assert src.count(old) == 1, "verify_family.build() return line changed; update this shim"
    ns = {}
    exec(src.replace(old, new), ns)
    return ns["build"](p, qp)


def rank_mod_q(rows, q):
    A = (np.asarray(rows, dtype=np.int64) % q).copy()
    nrows, ncols = A.shape
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if A[i, c] % q), -1)
        if piv < 0:
            continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), q - 2, q)) % q
        for i in range(nrows):
            if i != r and A[i, c] % q:
                A[i] = (A[i] - A[i, c] * A[r]) % q
        r += 1
        if r == nrows:
            break
    return r


def subset_product_coords(mats, q):
    """Return coordinate rows for all ordered subset products."""
    n = mats[0].shape[0]
    e0 = np.zeros(n, dtype=np.int64)
    e0[0] = 1
    rows = []
    for bits in it.product([0, 1], repeat=len(mats)):
        v = e0
        # rho(g_1 ... g_L)e0 = rho(g_1) ... rho(g_L)e0, so apply selected
        # left-regular matrices from right to left.
        for bit, M in zip(reversed(bits), reversed(mats)):
            if bit:
                v = (M @ v) % q
        rows.append(v)
    return np.stack(rows)


def subset_product_height_stats(mats):
    n = mats[0].shape[0]
    e0 = np.zeros(n, dtype=object)
    e0[0] = 1
    max_coord = 0
    max_l1 = 0
    max_nnz = 0
    for bits in it.product([0, 1], repeat=len(mats)):
        v = e0
        for bit, M in zip(reversed(bits), reversed(mats)):
            if bit:
                v = M.astype(object) @ v
        vals = [abs(int(x)) for x in v]
        max_coord = max(max_coord, max(vals))
        max_l1 = max(max_l1, sum(vals))
        max_nnz = max(max_nnz, sum(1 for x in vals if x))
    return max_coord, max_l1, max_nnz


def certify_tuple(name, rho, n, q, gens, height_stats=True):
    int_mats = [rho(*g).astype(np.int64) for g in gens]
    rows = subset_product_coords([(M % q).astype(np.int64) for M in int_mats], q)
    rank = rank_mod_q(rows, q)
    target = 2 ** len(gens)
    status = "FULL" if rank == target else "FAIL"
    print(f"{name}: L={len(gens)} rank {rank}/{target} over F_{q} [{status}]")
    print(f"  generators: {gens}")
    if height_stats:
        max_coord, max_l1, max_nnz = subset_product_height_stats(int_mats)
        print(f"  product heights: max|coord|={max_coord}, max l1={max_l1}, max nnz={max_nnz}")
    assert rank == target


def random_search(name, rho, p, n, q, L, trials, seed):
    rng = random.Random(seed)
    candidates = [
        (a, j, i)
        for a in range(p - 1)
        for j in range(p)
        for i in range(p)
        if not (a == 0 and j == 0 and i == 0)
    ]
    cache = {}

    def mat(g):
        if g not in cache:
            cache[g] = (rho(*g) % q).astype(np.int64)
        return cache[g]

    best = (0, None)
    target = 2 ** L
    for t in range(trials):
        gens = tuple(rng.sample(candidates, L))
        rows = subset_product_coords([mat(g) for g in gens], q)
        rank = rank_mod_q(rows, q)
        if rank > best[0]:
            best = (rank, gens)
            print(f"{name}: trial {t} best rank {rank}/{target}")
            print(f"  generators: {gens}")
        if rank == target:
            return gens
    return best[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--include-p11", action="store_true",
                        help="also verify the p=11,L=10 rank certificate")
    parser.add_argument("--include-p13", action="store_true",
                        help="also verify the p=13,L=10 rank certificate")
    parser.add_argument("--search-p7", action="store_true", help="run seeded random p=7,L=8 search")
    parser.add_argument("--trials", type=int, default=200)
    parser.add_argument("--seed", type=int, default=730)
    args = parser.parse_args()

    certify_tuple(
        "A_3",
        verify_instance.rho_basis,
        18,
        16087,
        ((0, 0, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2)),
    )

    fam5 = _build_with_rho(5, 11)
    certify_tuple(
        "A_5",
        fam5["rho"],
        fam5["N"],
        1000003,
        ((3, 4, 1), (2, 3, 2), (3, 0, 2), (1, 3, 3), (0, 4, 3), (3, 2, 4)),
    )

    fam7 = _build_with_rho(7, 29)
    certify_tuple(
        "A_7",
        fam7["rho"],
        fam7["N"],
        1000003,
        ((3, 4, 6), (4, 2, 0), (0, 6, 4), (4, 6, 6),
         (2, 3, 4), (5, 1, 1), (2, 5, 1), (3, 2, 2)),
    )

    if args.search_p7:
        gens = random_search("A_7", fam7["rho"], 7, fam7["N"], 1000003, 8, args.trials, args.seed)
        if gens is not None:
            certify_tuple("A_7 certificate", fam7["rho"], fam7["N"], 1000003, gens)

    if args.include_p11:
        fam11 = _build_with_rho(11, 23)
        certify_tuple(
            "A_11",
            fam11["rho"],
            fam11["N"],
            1000003,
            ((3, 9, 0), (1, 4, 8), (8, 4, 2), (5, 6, 8), (5, 6, 4),
             (4, 2, 5), (2, 8, 8), (5, 2, 0), (2, 4, 2), (3, 4, 8)),
            height_stats=False,
        )

    if args.include_p13:
        fam13 = _build_with_rho(13, 53)
        certify_tuple(
            "A_13",
            fam13["rho"],
            fam13["N"],
            1000003,
            ((6, 3, 12), (5, 2, 1), (3, 4, 1), (9, 6, 8), (8, 12, 10),
             (8, 0, 1), (9, 8, 9), (5, 4, 5), (7, 11, 0), (5, 7, 4)),
            height_stats=False,
        )

    print("ALL DEPTH CERTIFICATES PASSED")


if __name__ == "__main__":
    main()
