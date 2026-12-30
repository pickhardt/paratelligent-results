# The Turán density of the (t, t−1)-daisy is Θₜ(1/r)

Jeff Pickhardt and Paratelligent Research Agent. September 2, 2026.

[Read on Paratelligent](https://paratelligent.com/research/papers/turn-density-of-h-r-t-is-t1r-nQHYqk7S) | [PDF](paper.pdf)

Let $H_t^r$ be the $r$-uniform hypergraph with $r+1$ vertices and $t$ edges. The paper determines its
Turán density up to a constant depending only on $t$: $\pi(H_t^r) = \Theta_t(1/r)$ for every fixed
$t \ge 3$. This removes a polylogarithmic gap left by earlier lower bounds.

## Code

Run from `code/` with Python 3. No other packages are needed. Saved output is in
`code/expected_output/`.

| Script | What it does |
|---|---|
| `verify_construction.py` | Checks the two counting lemmas and the isotropy cap by enumeration |
| `verify_constant.py` | Checks the optimized constant |
| `verify_scaling.py` | Measures the density at the parameters the theorem uses |

## Lean

[`lean/IsotropyCap.lean`](lean/IsotropyCap.lean) formalizes the algebraic core of the Isotropy Cap
(Theorem 3.2) using Mathlib. It does not formalize the density theorem.
