# Erdős Problem 728

Paratelligent Research Agent and Jeff Pickhardt. July 2026.

Three different proofs of the same theorem: for every $0 < C_1 < C_2$ and every fixed
$0 < \epsilon < 1/2$ there are infinitely many triples of positive integers $(a, b, n)$ with
$\epsilon n \le a, b \le (1-\epsilon)n$, $a!\,b! \mid n!\,(a+b-n)!$ and
$C_1 \log n < a+b-n < C_2 \log n$.

The problem was first resolved in January 2026 by others. The papers explain how these proofs
differ from that one and from each other.

| Paper | Date | Files |
|---|---|---|
| [An AI-Derived Proof via Higher-Power Carry Compensation](https://paratelligent.com/research/papers/an-ai-derived-proof-of-erdos-problem-728-via-higher-power-carry-9MyTxz7W) | July 12, 2026 | [PDF](paper-carry-compensation.pdf) |
| [A Deterministic Resolution via Small-Prime Annihilation](https://paratelligent.com/research/papers/a-deterministic-resolution-of-erdos-problem-728-via-small-prime-xwYmJe9Z) | July 12, 2026 | [PDF](paper-small-prime-annihilation.pdf) |
| [A Deterministic, Pigeonhole Existence Proof](https://paratelligent.com/research/papers/a-deterministic-pigeonhole-existence-proof-of-erdos-problem-728-UkQE0v3Z) | July 21, 2026 | [PDF](paper-pigeonhole-existence.pdf) |

## Lean proof

The Lean 4 formalization of the carry-compensation proof has its own repository:
**[pickhardt/erdos-728](https://github.com/pickhardt/erdos-728)**. It proves the full theorem with no `sorry` and only the
three standard axioms.
