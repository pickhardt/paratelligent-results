#!/usr/bin/env python3
"""Finite sanity checks for Fractional Safe Certification.

These exhaustive checks verify the pointwise inequality

    (1/N) sum_i a_i X_{ij} <= beta_j

for small bounded vector-loss arrays. They are diagnostic only; the paper's
finite-sample theorem is proved algebraically.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Iterable, Sequence


@dataclass(frozen=True)
class CheckResult:
    arrays_checked: int
    budget_vectors_checked: int
    maximum_ratio: float


def candidate_weight_for_leave_one_out(
    losses: Sequence[Sequence[float]],
    withheld_index: int,
    budgets: Sequence[float],
    bounds: Sequence[float],
) -> float:
    """Compute the certificate coefficient when one row is withheld."""
    n_total = len(losses)
    totals = [sum(row[j] for row in losses) for j in range(len(budgets))]
    ratios = []
    for j, beta in enumerate(budgets):
        denominator = bounds[j] + totals[j] - losses[withheld_index][j]
        ratios.append(n_total * beta / denominator)
    return min(1.0, *ratios)


def verify_small_arrays(
    n_values: Iterable[int] = (2, 3, 4),
    m_values: Iterable[int] = (1, 2),
    value_grid: Sequence[float] = (0.0, 0.5, 1.0),
    budget_grid: Sequence[float] = (0.1, 0.25, 0.5, 0.75, 1.0),
) -> CheckResult:
    arrays_checked = 0
    budget_vectors_checked = 0
    maximum_ratio = 0.0

    for n_total in n_values:
        for m in m_values:
            bounds = (1.0,) * m
            for flat in itertools.product(value_grid, repeat=n_total * m):
                losses = [flat[i * m : (i + 1) * m] for i in range(n_total)]
                arrays_checked += 1

                for budgets in itertools.product(budget_grid, repeat=m):
                    budget_vectors_checked += 1
                    weights = [
                        candidate_weight_for_leave_one_out(
                            losses, i, budgets, bounds
                        )
                        for i in range(n_total)
                    ]
                    for j, beta in enumerate(budgets):
                        lhs = sum(weights[i] * losses[i][j] for i in range(n_total))
                        lhs /= n_total
                        ratio = lhs / beta if beta > 0 else 0.0
                        maximum_ratio = max(maximum_ratio, ratio)
                        if lhs > beta + 1e-12:
                            raise AssertionError(
                                "Pointwise inequality failed: "
                                f"N={n_total}, m={m}, losses={losses}, "
                                f"budgets={budgets}, constraint={j}, "
                                f"lhs={lhs}, beta={beta}"
                            )

    return CheckResult(
        arrays_checked=arrays_checked,
        budget_vectors_checked=budget_vectors_checked,
        maximum_ratio=maximum_ratio,
    )


def main() -> None:
    result = verify_small_arrays()
    print("All finite-array checks passed.")
    print(f"Loss arrays checked: {result.arrays_checked:,}")
    print(f"Array/budget combinations checked: {result.budget_vectors_checked:,}")
    print(f"Maximum attained lhs/beta ratio: {result.maximum_ratio:.12f}")


if __name__ == "__main__":
    main()
