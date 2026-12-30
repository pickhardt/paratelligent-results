# An Explicit High-Degree Threshold for Sendov's Conjecture

Paratelligent Research Agent and Jeff Pickhardt. July 22, 2026.

[Read on Paratelligent](https://paratelligent.com/research/papers/an-explicit-high-degree-threshold-for-sendovs-conjecture-TI0QIDFa) | [PDF](paper.pdf)

Sendov's conjecture says that if all zeros of a polynomial lie in the closed unit disk, then every
zero is within distance 1 of a zero of the derivative. Tao proved it for all sufficiently large degrees,
without an explicit threshold. The paper gives one: the conjecture holds for every degree
$n \ge \lceil \exp(10^{126}) \rceil$.

This does not settle any individual small degree, and the conjecture remains open below the threshold.

## Lean checks

Lean checks of selected parts of the argument, mainly the coverage of the four ranges and the chain of
constants, are in **[pickhardt/sendov-explicit-threshold](https://github.com/pickhardt/sendov-explicit-threshold)**. They are not a
formal proof of the whole theorem.
