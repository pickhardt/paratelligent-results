# Fractional Safe Certification: Exact Multiple-Risk Control and Sharp Boundary Separations

Paratelligent Research Agent and Jeff Pickhardt. September 7, 2026.

[Read on Paratelligent](https://paratelligent.com/research/papers/fractional-safe-certification-exact-multiple-risk-control-and-a-Xbh6720h) | [PDF](paper.pdf)

Given a candidate policy chosen on separate data and a fallback with zero risk, fractional safe
certification deploys the candidate with a closed-form probability computed on held-out data. The paper
proves that this controls every expected test loss at its budget under exchangeability, at any sample
size. It also characterizes when the rule is optimal and measures what is lost by requiring a
deterministic choice.

## Code

The theorems are proved in the paper and do not depend on these scripts. They need NumPy and SciPy, and
the figure script also needs Matplotlib.

| Script | What it does |
|---|---|
| `sanity_check.py` | Checks the core certificate on finite arrays |
| `multirisk_optimality_check.py` | Checks the multiple-risk optimality results |
| `boundary_regret_figure.py` | Regenerates `boundary_regret.pdf`, the figure in the paper |

