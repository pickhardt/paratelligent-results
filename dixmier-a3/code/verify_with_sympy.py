#!/usr/bin/env python3
"""Separate SymPy audit of the Keller map and its Weyl lift.

Unlike verify_counterexample.py, this script delegates polynomial expansion,
matrix algebra, differentiation, and Groebner-basis computation to SymPy.
"""

from __future__ import annotations

import sympy as sp


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(f"SymPy verification failed: {message}")


def expanded_matrix(matrix: sp.Matrix) -> sp.Matrix:
    return matrix.applyfunc(sp.expand)


def main() -> None:
    x, y, z = sp.symbols("x y z")
    variables = (x, y, z)
    t = 1 + x * y

    coordinate_images = sp.Matrix(
        [
            t**3 * z + y**2 * t * (4 + 3 * x * y),
            y + 3 * x * t**2 * z + 3 * x * y**2 * (4 + 3 * x * y),
            2 * x - 3 * x**2 * y - x**3 * z,
        ]
    ).applyfunc(sp.expand)

    jacobian = coordinate_images.jacobian(variables)
    determinant = sp.expand(jacobian.det())
    require(determinant == -2, f"det(J_F) = {determinant}, not -2")

    inverse_jacobian = expanded_matrix(jacobian.adjugate() / determinant)
    identity = sp.eye(3)
    require(
        expanded_matrix(jacobian * inverse_jacobian) == identity,
        "J_F * J_F^{-1} != I_3",
    )
    require(
        expanded_matrix(inverse_jacobian * jacobian) == identity,
        "J_F^{-1} * J_F != I_3",
    )

    # D_i is column i of J_F^{-1}.
    derivative_images = [
        [inverse_jacobian[row, column] for row in range(3)]
        for column in range(3)
    ]

    mixed_commutators = sp.Matrix(
        3,
        3,
        lambda i, j: sp.expand(
            sum(
                derivative_images[i][r]
                * sp.diff(coordinate_images[j], variables[r])
                for r in range(3)
            )
        ),
    )
    require(mixed_commutators == identity, "[D_i, f_j] != delta_ij")

    for i in range(3):
        for j in range(i + 1, 3):
            coefficients = [
                sp.expand(
                    sum(
                        derivative_images[i][r]
                        * sp.diff(derivative_images[j][component], variables[r])
                        - derivative_images[j][r]
                        * sp.diff(derivative_images[i][component], variables[r])
                        for r in range(3)
                    )
                )
                for component in range(3)
            ]
            require(coefficients == [0, 0, 0], f"[D_{i + 1}, D_{j + 1}] != 0")

    points = [
        (sp.Integer(0), sp.Integer(0), sp.Rational(-1, 4)),
        (sp.Integer(1), sp.Rational(-3, 2), sp.Rational(13, 2)),
        (sp.Integer(-1), sp.Rational(3, 2), sp.Rational(13, 2)),
    ]
    expected_image = (sp.Rational(-1, 4), sp.Integer(0), sp.Integer(0))
    require(len(set(points)) == 3, "collision points are not distinct")
    for point in points:
        substitutions = dict(zip(variables, point, strict=True))
        image = tuple(
            sp.expand(polynomial.subs(substitutions))
            for polynomial in coordinate_images
        )
        require(image == expected_image, f"{point} maps to {image}")

    fiber_basis = sp.groebner(
        [
            coordinate_images[0] + sp.Rational(1, 4),
            coordinate_images[1],
            coordinate_images[2],
        ],
        z,
        y,
        x,
        order="lex",
        domain=sp.QQ,
    )
    expected_basis = [
        sp.Poly(
            z - sp.Rational(27, 4) * x**2 + sp.Rational(1, 4),
            z,
            y,
            x,
            domain=sp.QQ,
        ),
        sp.Poly(y + sp.Rational(3, 2) * x, z, y, x, domain=sp.QQ),
        sp.Poly(x**3 - x, z, y, x, domain=sp.QQ),
    ]
    require(
        fiber_basis.polys == expected_basis,
        f"unexpected Groebner basis: {fiber_basis.polys}",
    )

    print(f"PASS: separate SymPy {sp.__version__} audit")
    print("PASS: det(J_F) = -2 and J_F^{-1} is two-sided")
    print("PASS: all mixed and derivative commutators")
    print("PASS: common fiber has lex basis")
    for polynomial in fiber_basis.polys:
        print(" ", polynomial.as_expr())


if __name__ == "__main__":
    main()
