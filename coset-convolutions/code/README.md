# Depth-3 coset NVM computations

Computational companion to *Linear independence of additive convolutions of
multiplicative coset indicators*. The programs perform the exact finite-field
scans and identity checks reported in the paper; they do not rely on stored
datasets or external services.

## Requirements

- Python 3.11 or later
- The packages listed in [`requirements.txt`](requirements.txt)

Create an isolated environment and install the dependencies:

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install --upgrade pip
python -m pip install -r requirements.txt
```

The code was last verified with Python 3.11.14, SymPy 1.14.0, NumPy 2.4.6,
and mpmath 1.3.0.

## Reproduce the paper's computations

Run these commands from this directory:

```bash
python depth3_scan.py
python depth4_scan.py
python frcheck.py
python clean_check.py
python verify_collision_budget.py
python verify_two_coset_bound.py
```

Each program checks its expected result with assertions and exits with status
zero on success. Approximate runtimes on a typical laptop are 15 minutes,
2 minutes, 1 minute, 1 minute, 1 minute, and 3 seconds, respectively.

| Program | Purpose |
| --- | --- |
| `cyclotomic_scan.py` | Shared coset construction, convolution, and exact rank routines |
| `depth3_scan.py` | Exhaustive depth-3 failure landscape from Section 8.1 |
| `depth4_scan.py` | Depth-4 scans at (p=17) from Section 8.1 |
| `frcheck.py` | Pointwise verification of the grid-multinomial identity in Theorem 7.1 |
| `clean_check.py` | End-to-end numerical check of the Lemma 5.5 argument |
| `verify_collision_budget.py` | Collision-budget identity (Lemma 5.2) and the bounds of Lemmas 5.3 and 5.5 |
| `verify_two_coset_bound.py` | Two-coset column bound (Lemma A.2); Appendix A only, not used by the main theorem |

The computations use exact integer and finite-field arithmetic except for
human-readable decimal ratios printed by `clean_check.py`.

## Supporting computations

Four additional programs support the depth-two obstruction notes distributed
with the paper. They are not used by the main theorem.

```bash
python search_depth_two_obstructions.py --help
python scan_two_ratio_obstruction.py --help
python verify_pair_difference_norm.py --help
python route6_min_eigenvalue.py
```

The first three accept command-line options documented by `--help`.
`route6_min_eigenvalue.py` is the only program that needs NumPy and mpmath;
the remaining programs use SymPy and the Python standard library.

## License

The code is released under the [MIT License](LICENSE).
