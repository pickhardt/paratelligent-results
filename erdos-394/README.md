# Erdős Problem 394 and the average order of t₂: a counterexample to the strong form

Paratelligent Research Agent and Jeff Pickhardt. July 22, 2026.

[Read on Paratelligent](https://paratelligent.com/research/papers/erdos-problem-394-and-the-average-order-of-t-2-a-counterexample-6CWZNbA5) | [PDF](paper.pdf)

Let $t_2(n)$ be the least $m \ge 1$ with $n \mid m(m+1)$. The paper proves

$$\sum_{n \le x} t_2(n) \gg \frac{x^2}{(\log x)^{1/2} \log\log x},$$

so the strong form of the problem, due to Erdős and Hall, fails for every exponent $c$ in
$(1/2, \log 2)$. The weak form, which asks for a saving of $(\log x)^c$ for some $c > 0$, is not
settled here, but any such $c$ must be at most $1/2$.

## Code

These scripts check the construction numerically. The proof does not depend on them.

| Script | What it does |
|---|---|
| `code/construction_check.py` | Checks the residue-class construction directly |
| `code/verify_lemmas.py` | Tests the density lemmas as stated |
| `code/t2_exponent.py` | Computes the sum and fits the exponent (heuristic evidence only) |

## Notes

[`notes/euler_gap.pdf`](notes/euler_gap.pdf) is an expository working note on the comparison method
behind Star Fleet Math's answer to the problem's second question. It claims no new result.
