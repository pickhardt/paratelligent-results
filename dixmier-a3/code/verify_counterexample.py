#!/usr/bin/env python3
"""Exact, dependency-free verification of a Dixmier candidate in A_3(Q).

The Weyl algebra convention is

    [d_i, x_j] = d_i*x_j - x_j*d_i = delta_ij.

For a Keller map F=(f_1,f_2,f_3), let J=(partial f_i/partial x_j).
The proposed endomorphism is

    x_i |-> f_i,
    d_i |-> D_i = sum_j (J^{-1})_{j,i} d_j.

Only commutators of first-order differential operators are needed, so all
checks reduce to exact arithmetic in Q[x,y,z].
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from typing import Iterable


N_VARS = 3
ZERO_EXP = (0,) * N_VARS
EXPECTED_CERTIFICATE_SHA256 = (
    "8ed06b625572e53af9377805b761fc75b61e5b63243857f8b94d31f42f9676d0"
)


def require(condition: bool, message: str) -> None:
    """Enforce a verification condition even when Python runs with -O."""
    if not condition:
        raise RuntimeError(f"verification failed: {message}")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--emit-certificate",
        action="store_true",
        help="emit the complete canonical coefficient/collision data as JSON",
    )
    return parser.parse_args()


def canonical_fraction(value: Fraction) -> list[int]:
    return [value.numerator, value.denominator]


def _q(value: int | Fraction) -> Fraction:
    return value if isinstance(value, Fraction) else Fraction(value)


@dataclass(frozen=True)
class Poly:
    """Sparse polynomial over Q in x,y,z."""

    terms: dict[tuple[int, int, int], Fraction]

    def __post_init__(self) -> None:
        cleaned = {
            tuple(exp): _q(coeff)
            for exp, coeff in self.terms.items()
            if coeff != 0
        }
        for exp in cleaned:
            if len(exp) != N_VARS or any(e < 0 for e in exp):
                raise ValueError(f"invalid exponent: {exp}")
        object.__setattr__(self, "terms", cleaned)

    @staticmethod
    def constant(value: int | Fraction) -> "Poly":
        value = _q(value)
        return Poly({ZERO_EXP: value} if value else {})

    @staticmethod
    def variable(index: int) -> "Poly":
        exp = [0] * N_VARS
        exp[index] = 1
        return Poly({tuple(exp): Fraction(1)})

    def __add__(self, other: int | Fraction | "Poly") -> "Poly":
        other = as_poly(other)
        out = dict(self.terms)
        for exp, coeff in other.terms.items():
            out[exp] = out.get(exp, Fraction(0)) + coeff
            if out[exp] == 0:
                del out[exp]
        return Poly(out)

    def __radd__(self, other: int | Fraction | "Poly") -> "Poly":
        return self + other

    def __neg__(self) -> "Poly":
        return Poly({exp: -coeff for exp, coeff in self.terms.items()})

    def __sub__(self, other: int | Fraction | "Poly") -> "Poly":
        return self + (-as_poly(other))

    def __rsub__(self, other: int | Fraction | "Poly") -> "Poly":
        return as_poly(other) - self

    def __mul__(self, other: int | Fraction | "Poly") -> "Poly":
        other = as_poly(other)
        out: dict[tuple[int, int, int], Fraction] = {}
        for left_exp, left_coeff in self.terms.items():
            for right_exp, right_coeff in other.terms.items():
                exp = tuple(
                    left_exp[i] + right_exp[i] for i in range(N_VARS)
                )
                out[exp] = out.get(exp, Fraction(0)) + left_coeff * right_coeff
        return Poly(out)

    def __rmul__(self, other: int | Fraction | "Poly") -> "Poly":
        return self * other

    def __pow__(self, exponent: int) -> "Poly":
        if exponent < 0:
            raise ValueError("negative polynomial exponent")
        base = self
        result = Poly.constant(1)
        while exponent:
            if exponent & 1:
                result = result * base
            base = base * base
            exponent //= 2
        return result

    def __truediv__(self, scalar: int | Fraction) -> "Poly":
        scalar = _q(scalar)
        if scalar == 0:
            raise ZeroDivisionError
        return Poly({exp: coeff / scalar for exp, coeff in self.terms.items()})

    def diff(self, index: int) -> "Poly":
        out: dict[tuple[int, int, int], Fraction] = {}
        for exp, coeff in self.terms.items():
            if exp[index]:
                new_exp = list(exp)
                new_exp[index] -= 1
                out[tuple(new_exp)] = coeff * exp[index]
        return Poly(out)

    def evaluate(self, point: Iterable[int | Fraction]) -> Fraction:
        values = tuple(_q(value) for value in point)
        if len(values) != N_VARS:
            raise ValueError("wrong point dimension")
        return sum(
            coeff
            * values[0] ** exp[0]
            * values[1] ** exp[1]
            * values[2] ** exp[2]
            for exp, coeff in self.terms.items()
        )

    def canonical(self) -> list[list[object]]:
        return [
            [list(exp), coeff.numerator, coeff.denominator]
            for exp, coeff in sorted(self.terms.items())
        ]

    def is_constant(self, value: int | Fraction) -> bool:
        return self == Poly.constant(value)


def as_poly(value: int | Fraction | Poly) -> Poly:
    return value if isinstance(value, Poly) else Poly.constant(value)


def det2(matrix: list[list[Poly]]) -> Poly:
    return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]


def minor3(matrix: list[list[Poly]], row: int, col: int) -> list[list[Poly]]:
    return [
        [matrix[i][j] for j in range(3) if j != col]
        for i in range(3)
        if i != row
    ]


def det3(matrix: list[list[Poly]]) -> Poly:
    return sum(
        ((-1) ** col) * matrix[0][col] * det2(minor3(matrix, 0, col))
        for col in range(3)
    )


def inverse3(matrix: list[list[Poly]], determinant: Fraction) -> list[list[Poly]]:
    # (M^{-1})_{row,col} = cofactor(M)_{col,row} / det(M).
    return [
        [
            ((-1) ** (row + col))
            * det2(minor3(matrix, col, row))
            / determinant
            for col in range(3)
        ]
        for row in range(3)
    ]


def matmul(
    left: list[list[Poly]], right: list[list[Poly]]
) -> list[list[Poly]]:
    return [
        [
            sum(left[i][k] * right[k][j] for k in range(3))
            for j in range(3)
        ]
        for i in range(3)
    ]


def apply_vector_field(coefficients: list[Poly], polynomial: Poly) -> Poly:
    return sum(
        coefficients[j] * polynomial.diff(j) for j in range(N_VARS)
    )


def vector_field_commutator(
    left: list[Poly], right: list[Poly]
) -> list[Poly]:
    # If D=sum a_j partial_j and E=sum b_j partial_j, then
    # [D,E]=sum (D(b_j)-E(a_j)) partial_j.
    return [
        apply_vector_field(left, right[j])
        - apply_vector_field(right, left[j])
        for j in range(N_VARS)
    ]


def main() -> None:
    args = parse_args()
    x, y, z = (Poly.variable(i) for i in range(3))
    t = 1 + x * y

    f1 = t**3 * z + y**2 * t * (4 + 3 * x * y)
    f2 = y + 3 * x * t**2 * z + 3 * x * y**2 * (4 + 3 * x * y)
    f3 = 2 * x - 3 * x**2 * y - x**3 * z
    coordinate_images = [f1, f2, f3]

    jacobian = [
        [coordinate_images[i].diff(j) for j in range(3)]
        for i in range(3)
    ]
    jacobian_determinant = det3(jacobian)
    require(
        jacobian_determinant.is_constant(-2),
        f"det(J_F) is {jacobian_determinant.canonical()}, not -2",
    )

    inverse_jacobian = inverse3(jacobian, Fraction(-2))
    identity = [
        [Poly.constant(i == j) for j in range(3)] for i in range(3)
    ]
    require(
        matmul(jacobian, inverse_jacobian) == identity,
        "J_F * J_F^{-1} != I_3",
    )
    require(
        matmul(inverse_jacobian, jacobian) == identity,
        "J_F^{-1} * J_F != I_3",
    )

    # D_i is column i of J^{-1}.
    derivative_images = [
        [inverse_jacobian[j][i] for j in range(3)] for i in range(3)
    ]

    mixed_commutators = [
        [
            apply_vector_field(derivative_images[i], coordinate_images[j])
            for j in range(3)
        ]
        for i in range(3)
    ]
    require(
        mixed_commutators == identity,
        "[D_i, f_j] != delta_ij",
    )

    derivative_commutators: dict[str, list[Poly]] = {}
    for i in range(3):
        for j in range(i + 1, 3):
            commutator = vector_field_commutator(
                derivative_images[i], derivative_images[j]
            )
            require(
                commutator == [Poly.constant(0)] * 3,
                f"[D_{i + 1}, D_{j + 1}] != 0",
            )
            derivative_commutators[f"{i + 1},{j + 1}"] = commutator

    points = [
        (Fraction(0), Fraction(0), Fraction(-1, 4)),
        (Fraction(1), Fraction(-3, 2), Fraction(13, 2)),
        (Fraction(-1), Fraction(3, 2), Fraction(13, 2)),
    ]
    images = [
        tuple(polynomial.evaluate(point) for polynomial in coordinate_images)
        for point in points
    ]
    expected_image = (Fraction(-1, 4), Fraction(0), Fraction(0))
    require(
        images == [expected_image] * 3,
        "the three claimed points do not have the claimed common image",
    )
    require(len(set(points)) == 3, "the collision points are not distinct")

    coefficient_data = {
        "coordinate_images": [p.canonical() for p in coordinate_images],
        "inverse_jacobian": [
            [entry.canonical() for entry in row] for row in inverse_jacobian
        ],
    }
    digest = hashlib.sha256(
        json.dumps(coefficient_data, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()
    require(
        digest == EXPECTED_CERTIFICATE_SHA256,
        f"certificate digest changed: {digest}",
    )

    certificate_data = {
        "schema": "dixmier-a3-candidate-v1",
        "field": "Q",
        "weyl_convention": "[d_i,x_j]=delta_ij",
        "jacobian_determinant": canonical_fraction(Fraction(-2)),
        **coefficient_data,
        "derivative_images": [
            [entry.canonical() for entry in vector_field]
            for vector_field in derivative_images
        ],
        "collision_points": [
            [canonical_fraction(value) for value in point] for point in points
        ],
        "collision_image": [
            canonical_fraction(value) for value in expected_image
        ],
        "verified_claims": [
            "J_F*J_F_inverse=I_3",
            "J_F_inverse*J_F=I_3",
            "[D_i,f_j]=delta_ij",
            "[D_i,D_j]=0",
            "three_distinct_points_have_the_claimed_common_image",
        ],
        "coefficient_sha256": digest,
    }
    if args.emit_certificate:
        print(json.dumps(certificate_data, indent=2, sort_keys=True))
        return

    print("PASS: det(J_F) = -2")
    print("PASS: J_F * J_F^{-1} = J_F^{-1} * J_F = I_3")
    print("PASS: [D_i, f_j] = delta_ij for all i,j")
    print("PASS: [D_i, D_j] = 0 for all i,j")
    print("PASS: three distinct rational points map to (-1/4,0,0)")
    print(
        "term counts: F =",
        [len(p.terms) for p in coordinate_images],
        "; J^{-1} rows =",
        [[len(entry.terms) for entry in row] for row in inverse_jacobian],
    )
    print("certificate sha256:", digest)


if __name__ == "__main__":
    main()
