"""Independent diagnostics for the manuscript's sharp multiple-risk results.

Requires numpy and scipy. Run with Python 3. The LP constraints are generated
from every full-data histogram, without assuming the proposed characterization.
These finite checks complement, and do not replace, the proofs in the paper.
"""

from fractions import Fraction
from itertools import product
from math import comb, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, vstack
from scipy.stats import binom, norm


def histograms(total, size):
    if size == 1:
        yield (total,)
    else:
        for count in range(total + 1):
            for tail in histograms(total - count, size - 1):
                yield (count,) + tail


def problem(n, budgets, alphabet=None):
    budgets = np.asarray(budgets)
    m = len(budgets)
    if alphabet is None:
        alphabet = list(product((0, 1), repeat=m))
    alphabet = np.asarray(alphabet)
    states = list(histograms(n, len(alphabet)))
    index = {k: i for i, k in enumerate(states)}
    full = list(histograms(n + 1, len(alphabet)))

    # Conditional test risk on each full multiset, for each risk coordinate.
    constraints = lil_matrix((len(full) * m, len(states)))
    bounds = np.tile(budgets, len(full))
    for ti, t in enumerate(full):
        for xi, count in enumerate(t):
            if count:
                k = list(t)
                k[xi] -= 1
                ki = index[tuple(k)]
                for j in range(m):
                    constraints[ti * m + j, ki] += (
                        count * alphabet[xi, j] / (n + 1)
                    )

    # Edges that increase one observed loss. On the cube they generate the
    # entire coordinatewise partial order. They are unused for categorical LPs.
    edges = []
    atom_index = {tuple(x): i for i, x in enumerate(alphabet)}
    for ki, k in enumerate(states):
        for xi, count in enumerate(k):
            if count:
                for j in range(m):
                    if alphabet[xi, j] == 0:
                        y = list(alphabet[xi])
                        y[j] = 1
                        if tuple(y) not in atom_index:
                            continue
                        target = list(k)
                        target[xi] -= 1
                        target[atom_index[tuple(y)]] += 1
                        edges.append((ki, index[tuple(target)]))
    monotonicity = lil_matrix((len(edges), len(states)))
    for i, (lo, hi) in enumerate(edges):
        monotonicity[i, hi] = 1
        monotonicity[i, lo] = -1

    counts = np.asarray(states) @ alphabet
    fsc = np.minimum(1, np.min((n + 1) * budgets / (counts + 1), axis=1))
    return states, constraints.tocsr(), bounds, monotonicity.tocsr(), fsc


def solve(objective, constraints, bounds, variable_bounds=(0, 1)):
    result = linprog(
        objective, A_ub=constraints, b_ub=bounds,
        bounds=variable_bounds, method="highs",
    )
    assert result.success, result.message
    return result.x


def check_greatest_rule(constraints, bounds, fsc):
    assert np.max(constraints @ fsc - bounds) < 1e-9
    optimum = solve(-np.ones(len(fsc)), constraints, bounds)
    assert np.max(np.abs(optimum - fsc)) < 1e-8
    checked = 0
    if len(fsc) <= 36:
        for ki in range(len(fsc)):
            objective = np.zeros(len(fsc))
            objective[ki] = -1
            optimum = solve(objective, constraints, bounds)
            assert abs(optimum[ki] - fsc[ki]) < 1e-8
            checked += 1
    return checked


def check_binary_cube():
    cases = coordinates = 0
    for m, sizes in ((1, range(1, 6)), (2, range(1, 6)), (3, range(1, 4))):
        for n in sizes:
            for budgets in ((.2,) * m, (.5,) * m, tuple(np.linspace(.2, .7, m))):
                _, A, b, M, fsc = problem(n, budgets)
                constraints = vstack([A, M]).tocsr()
                bounds = np.concatenate([b, np.zeros(M.shape[0])])
                coordinates += check_greatest_rule(constraints, bounds, fsc)
                # No monotonicity: can a valid rule dominate FSC everywhere?
                optimum = solve(
                    -np.ones(len(fsc)), A, b,
                    np.column_stack([fsc, np.ones(len(fsc))]),
                )
                assert np.max(np.abs(optimum - fsc)) < 1e-8
                cases += 1
    print(f"Binary cube: {cases} monotone LPs, {coordinates} coordinate optima, "
          f"{cases} unrestricted admissibility LPs passed.")


def check_categorical():
    cases = coordinates = 0
    for m in (2, 3, 4):
        for n in range(1, 5):
            for include_zero in (False, True):
                alphabet = list(np.eye(m, dtype=int))
                if include_zero:
                    alphabet.append(np.zeros(m, dtype=int))
                weights = np.arange(1, m + 1)
                for budgets in (np.ones(m) / m, weights / weights.sum()):
                    _, A, b, _, fsc = problem(n, budgets, alphabet)
                    coordinates += check_greatest_rule(A, b, fsc)
                    if not include_zero:
                        assert np.max(fsc) < 1 - 1e-9
                    cases += 1
    print(f"Categorical risks: {cases} unrestricted LPs and "
          f"{coordinates} coordinate optima passed.")


def check_overlapping_counterexample():
    alphabet = list(product((0, 1), repeat=2))
    target = (0, 0, 1, 1)
    candidate_probability = Fraction(3, 8)
    for full in histograms(3, len(alphabet)):
        for j in range(2):
            risk = Fraction(0)
            for xi, count in enumerate(full):
                if count:
                    remaining = list(full)
                    remaining[xi] -= 1
                    if tuple(remaining) == target:
                        risk += Fraction(count, 3) * candidate_probability * alphabet[xi][j]
            assert risk <= Fraction(1, 4)
    assert candidate_probability > Fraction(1, 4)  # FSC at the target.
    print("Overlapping-risk counterexample: every full multiset passed exactly.")


def check_complementary_identity():
    checked = 0
    for n in range(1, 61):
        for denominator in range(2, 16):
            for numerator in range(1, denominator):
                beta = Fraction(numerator, denominator)
                N = n + 1
                regret = Fraction(0)
                for k in range(n + 1):
                    a = min(Fraction(1), N * beta / (k + 1),
                            N * (1 - beta) / (n - k + 1))
                    assert a < 1
                    regret += (comb(n, k) * beta**k * (1 - beta)**(n - k)
                               * (1 - a))
                h = (n + 2) * numerator // denominator
                exact = comb(N, h) * beta**h * (1 - beta)**(N - h)
                assert regret == exact, (n, beta, regret, exact)
                checked += 1
    print(f"Complementary risks: {checked} exact rational regret identities "
          "and deterministic-fallback checks passed.")


def show_independent_boundary_limits():
    n = 10000
    beta = .5
    k = np.arange(n + 1)
    marginal_cdf = binom.cdf(k, n, beta)
    fallback = np.maximum(0, 1 - (n + 1) * beta / (k + 1))
    print(f"Independent active risks at beta={beta}, n={n}:")
    for m in (1, 2, 3):
        max_pmf = np.diff(np.r_[0, marginal_cdf**m])
        scaled_regret = sqrt(n) * (max_pmf @ fallback)
        constant = sqrt((1 - beta) / beta) * quad(
            lambda z: 1 - norm.cdf(z)**m, 0, np.inf,
        )[0]
        h = int((n + 1) * beta)
        deterministic = 1 - binom.cdf(h - 1, n, beta)**m
        assert abs(scaled_regret - constant) < .02
        assert abs(deterministic - (1 - 2**(-m))) < .02
        print(f"  m={m}: sqrt(n)*randomized regret={scaled_regret:.6f}, "
              f"limit={constant:.6f}; deterministic regret={deterministic:.6f}, "
              f"limit={1 - 2**(-m):.6f}")


if __name__ == "__main__":
    check_binary_cube()
    check_categorical()
    check_overlapping_counterexample()
    check_complementary_identity()
    show_independent_boundary_limits()
