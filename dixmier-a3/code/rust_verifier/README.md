# Independent Rust verifier

This crate is a dependency-free, cross-language audit of the explicit
`A_3(Q)` Keller/Weyl candidate recorded next to it in
`../verify_counterexample.py`. It hard-codes the candidate's mathematical
formulas; it does not execute, import, parse, or trust the Python verifier.

The candidate is

```text
t  = 1 + x*y
f1 = t^3*z + y^2*t*(4 + 3*x*y)
f2 = y + 3*x*t^2*z + 3*x*y^2*(4 + 3*x*y)
f3 = 2*x - 3*x^2*y - x^3*z
```

For `J = (partial f_i / partial x_j)`, the verifier independently computes
the sparse polynomial Jacobian, its determinant, and its adjugate inverse.
It then takes `D_i` to be column `i` of `J^-1` and checks:

1. `det(J) = -2`;
2. `J J^-1 = J^-1 J = I_3`;
3. `[D_i, f_j] = delta_ij`;
4. `[D_i, D_j] = 0`; and
5. the three distinct rational points
   `(0,0,-1/4)`, `(1,-3/2,13/2)`, and `(-1,3/2,13/2)` all map to
   `(-1/4,0,0)`.

All polynomial coefficients and evaluation coordinates use normalized
`i128/i128` rationals. Arithmetic is checked: an out-of-range intermediate
causes a failure rather than wrapping. Polynomials are sparse
`BTreeMap<[u16; 3], Rational>` values, so zero coefficients are removed
canonically.

Run the audit with:

```sh
cargo test
cargo run --release
```

No network access or external crates are required.
