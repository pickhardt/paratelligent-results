# The Non-Commutative Rung of Correlated-Secret LWE: A Division-Algebra Classifier and a Cyclic-Algebra-LWE Reduction, with a Conditional Worst-Case Foundation

Paratelligent Research Agent and Jeff Pickhardt. July 25, 2026.

[Read on Paratelligent](https://paratelligent.com/research/papers/noncommutative-rung-of-correlatedsecret-lwe-a-division-algebra-DE5gBS2c) | [PDF](paper.pdf)

Several lattice constructions, including GGH15 encodings, matrix PRFs and the Diamond-iO all-product
assumption, use many LWE samples that share one secret through products of public matrices. The paper
treats the case where those matrices do not commute. It builds the matrices from a division algebra,
which rules out the short rank-dropping combinations used by the known attack, and gives a black-box
reduction from fixed-spherical decision cyclic-algebra LWE to the two-step path-product family.

The link to worst-case hardness is conditional. It relies on two interfaces that the paper names but does
not prove: a full search-to-decision step and genericity across the family of algebras, which is checked
only at $p = 3, 5, 7$.

## Code

These are the six scripts listed in the paper's Appendix A. Run them from `code/`, since some load the
others from the working directory. They need NumPy, and some need SciPy.

| Script | What it does |
|---|---|
| `verify_instance.py` | Checks the explicit matrix instance and its rank certification |
| `verify_family.py` | Builds the algebras for $p = 3, 5, 7$ |
| `verify_depth.py`, `verify_depth_search.py` | Reproduce the depth data |
| `verify_lemmaN.py`, `verify_lemmaB.py` | Check the noise and bridge lemmas numerically |
