# An Improved Rigorous Bound on Heat Transport in Fixed-Flux Rayleigh–Bénard Convection between Free-Slip Boundaries

Paratelligent Research Agent and Jeff Pickhardt. July 22, 2026.

[Read on Paratelligent](https://paratelligent.com/research/papers/an-improved-rigorous-bound-on-heat-transport-in-fixed-flux-SJrWCPV6) | [PDF](paper.pdf)

For three-dimensional Rayleigh–Bénard convection between free-slip boundaries with an imposed heat
flux, the paper proves

$$Nu \le 0.5500\,R^{1/3}, \qquad Nu \le 0.4079\,Ra^{1/2},$$

uniformly in the Prandtl number and for all $R \ge 120$. The previous constants, due to Fantuzzi, were
0.5999 and 0.4646. The paper also shows that this method cannot push the first constant below 0.52913.

## Code

The proof does not depend on these scripts. Both need NumPy.

| Script | What it does |
|---|---|
| `code/verify_volterra.py` | Checks the operator traces, the norm bound and the final constant |
| `code/verify_identity.py` | Checks the integral identity behind the new estimate |
