"""Check the proportional-parameter optimisation in Proposition 5.4.

The bound the construction gives at finite r, with ground field F_q and m vertices, is
    p_fav  * p_safe * blowup
where (Lemma 4.1) p_fav is exact, (Lemma 4.3) the danger probability is exactly q^-2 and
the dangerous events are independent across the m-r outside vertices, and (Lemma 5.2) the
blow-up multiplies the density by prod_{i<r}(1 - i/m).  Writing q = beta*r, m = alpha*r^2,
r times this tends to F(alpha,beta) = (1/beta) exp(-1/beta - alpha/beta^2 - 1/(2 alpha)).
"""
from math import exp, prod, sqrt


def exact_bound(r, q, m):
    """r * (the bound on pi(H_3^r)) at finite parameters."""
    d = r - 1
    p_fav = (1 - 1/q)**d * prod(1 - q**-i for i in range(1, d+1)) * (1 - q**-d) / q
    p_safe = (1 - q**-2)**(m - r)
    blowup = prod(1 - i/m for i in range(r))
    return r * p_fav * p_safe * blowup


def F(alpha, beta):
    return (1/beta) * exp(-1/beta - alpha/beta**2 - 1/(2*alpha))


def is_odd_prime(n):
    return n > 2 and n % 2 == 1 and all(n % j for j in range(3, int(n**0.5)+1, 2))


if __name__ == "__main__":
    beta, alpha = 1 + sqrt(2), (1 + sqrt(2))/sqrt(2)
    target = (sqrt(2) - 1)/exp(1)
    print(f"proportional-scaling optimum:  beta = 1+sqrt2 = {beta:.6f}, "
          f"alpha = beta/sqrt2 = {alpha:.6f}")
    print(f"  exponent  1/beta + alpha/beta^2 + 1/(2 alpha) = "
          f"{1/beta + alpha/beta**2 + 1/(2*alpha):.12f}   (claim: exactly 1)")
    print(f"  F(alpha,beta) = {F(alpha, beta):.8f}   (sqrt2-1)/e = {target:.8f}")

    best = max((F(a/200, b/200), a/200, b/200)
               for a in range(20, 1200) for b in range(60, 1600))
    print(f"  grid search over (0.1,6]x(0.3,8]:  max {best[0]:.8f} at "
          f"alpha={best[1]:.3f} beta={best[2]:.3f}")
    assert abs(best[0] - target) < 1e-5, "grid search disagrees with the closed form"

    print("\nfinite r, q = least odd prime >= beta*r, m = round(alpha*r^2):")
    print(f"{'r':>6} {'q':>8} {'m':>11} {'r * bound':>12}")
    for r in (10, 25, 50, 100, 200, 400, 800, 1600, 3200):
        q = int(beta*r)
        while not is_odd_prime(q):
            q += 1
        m = round(alpha*r*r)
        print(f"{r:>6} {q:>8} {m:>11} {exact_bound(r, q, m):>12.6f}")
    print(f"{'':>6} {'':>8} {'limit':>11} {target:>12.6f}")

    print("\nfor comparison, the explicit parameters of Theorem 5.1 (q in (2r,4r], m = 2r^2):")
    for r in (10, 100, 1000):
        q = 2*r + 1
        while not is_odd_prime(q):
            q += 1
        print(f"  r={r:<5} q={q:<6} m={2*r*r:<9} r*bound = {exact_bound(r, q, 2*r*r):.6f}"
              f"   (Theorem 5.1 states only 3/256 = {3/256:.6f})")
    print("\nALL CHECKS PASSED")
