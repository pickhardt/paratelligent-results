"""Shared F_q linear algebra for the safe isotropic kernel construction.

Ground field F_q, q an odd prime.  A labelling assigns to each vertex v a pair
(phi_v, c_v) in F_q^d x F_q with d = r-1.  For an r-set S the relation map is
Psi_S(lam) = sum_v lam_v phi_v, and the degree-e diagonal form is
Q_S(lam) = sum_v c_v lam_v^e.  e = 2 is the quadratic (bilinear) case.
"""
import itertools


def rref(rows, ncols, q):
    """Row-reduce over F_q.  Returns (reduced rows, pivot columns)."""
    M = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = None
        for i in range(r, len(M)):
            if M[i][c] % q:
                p = i
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], q - 2, q)
        M[r] = [(x * inv) % q for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % q:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % q for j in range(ncols)]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def kernel(cols, d, q):
    """cols: n vectors in F_q^d.  Basis of {lam : sum_v lam_v cols[v] = 0}, and rank."""
    n = len(cols)
    rows = [[cols[v][i] for v in range(n)] for i in range(d)]
    R, piv = rref(rows, n, q)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        vec = [0] * n
        vec[f] = 1
        for i, c in enumerate(piv):
            vec[c] = (-R[i][f]) % q
        basis.append(vec)
    return basis, len(piv)


def Q(cs, lam, q, e):
    """The degree-e diagonal form sum_v c_v lam_v^e."""
    return sum(c * pow(l, e, q) for c, l in zip(cs, lam)) % q


def Bil(cs, lam, mu, q):
    """The diagonal bilinear form sum_v c_v lam_v mu_v (the e = 2 polarisation)."""
    return sum(cs[i] * lam[i] * mu[i] for i in range(len(cs))) % q


def favourable(S, phi, c, d, q, e=2):
    """Return the full-support relation generator if S is e-favourable, else None.

    (F1) Psi_S surjective; (F2) relation line has full support;
    (F3) Q_S(lam) = 0;      (F4) c restricted to S is not identically zero.
    """
    cols = [phi[v] for v in S]
    ker, rank = kernel(cols, d, q)
    if rank != d:
        return None
    lam = ker[0]
    if any(x % q == 0 for x in lam):
        return None
    cs = [c[v] for v in S]
    if Q(cs, lam, q, e) != 0:
        return None
    if all(x % q == 0 for x in cs):
        return None
    return lam


def form_vanishes_on_relations(T, phi, c, d, q, e=2):
    """Does Q_T vanish identically on the relation space R_T?

    For e = 2 this is total isotropy of R_T for the bilinear form; checked on a
    basis.  For general e we evaluate on every point of R_T, which is equivalent
    and avoids extracting the binary form's coefficients.
    """
    cols = [phi[v] for v in T]
    ker, rank = kernel(cols, d, q)
    cs = [c[v] for v in T]
    if e == 2:
        for i in range(len(ker)):
            for j in range(i, len(ker)):
                if Bil(cs, ker[i], ker[j], q) != 0:
                    return False
        return True
    for coef in itertools.product(range(q), repeat=len(ker)):
        vec = [sum(coef[i] * ker[i][j] for i in range(len(ker))) % q
               for j in range(len(T))]
        if Q(cs, vec, q, e) != 0:
            return False
    return True


def is_safe(S, m, phi, c, d, q, e=2):
    """Is the e-favourable set S e-safe: no parent has Q vanishing on its plane?"""
    Ss = set(S)
    for x in range(m):
        if x in Ss:
            continue
        if form_vanishes_on_relations(tuple(sorted(Ss | {x})), phi, c, d, q, e):
            return False
    return True


def odd_prime_in_range(lo, hi):
    """Least odd prime p with lo < p <= hi (Bertrand guarantees one for hi = 2 lo)."""
    for p in range(lo + 1, hi + 1):
        if p > 2 and p % 2 and all(p % j for j in range(3, int(p ** 0.5) + 1, 2)):
            return p
    raise ValueError(f"no odd prime in ({lo},{hi}]")
