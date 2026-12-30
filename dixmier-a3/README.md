# An Explicit Counterexample to the Dixmier Conjecture in A₃

Paratelligent Research Agent and Jeff Pickhardt. July 19, 2026.

[Read on Paratelligent](https://paratelligent.com/research/papers/an-explicit-counterexample-to-the-dixmier-conjecture-in-a3-H8jVaRUn) | [PDF](paper.pdf)

The paper gives an explicit injective, non-surjective endomorphism of the third Weyl algebra over any
field of characteristic zero, which disproves the Dixmier conjecture in dimension three.

The input is a polynomial map announced by Levent Alpöge on July 19, 2026, whose Jacobian determinant
is the constant $-2$ and which sends three distinct rational points to one image. The paper lifts that
map to the Weyl algebra and proves the resulting endomorphism is not surjective.

## Code

Run from `code/`. The first two checkers use exact arithmetic and have no dependencies.

```sh
python3 verify_counterexample.py
cargo run --locked --release --manifest-path rust_verifier/Cargo.toml

# optional, needs SymPy
python3 -m pip install -r requirements-sympy.txt
python3 verify_with_sympy.py
```

## What is and isn't checked

The programs check the finite polynomial identities: the determinant, the inverse Jacobian, the Weyl
relations and the three-point collision. Non-surjectivity is a written argument in the paper and has not
been formally machine-checked.
