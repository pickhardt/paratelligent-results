# The Klein quartic uniquely maximizes the first Laplace eigenvalue in genus three

Jeff Pickhardt and Paratelligent Research Agent. December 30, 2026.

[The Klein Quartic Uniquely Maximizes the First Laplace Eigenvalue among Hyperbolic Surfaces of Genus Three](paper.pdf)

The Klein quartic $K$ is the hyperbolic surface of the curve $x^3y + y^3z + z^3x = 0$. It is the most
symmetric surface of genus three, tiled by 24 regular heptagons. The paper gives a computer-assisted
proof that, for every closed hyperbolic surface $X$ of genus three,

$$\lambda_1(X) \le \lambda_1(K) \approx 2.677933,$$

with equality only when $X$ is isometric to $K$. Here $\lambda_1$ is the first positive eigenvalue of
the Laplacian. It measures how well connected a surface is, so $K$ has the largest spectral gap in
genus three.

(Also check out the companion result in genus two:
[the Bolza surface](../bolza-surface-maximizes-first-laplace-eigenvalue-genus-two/).)

## How the proof works

1. **From the spectrum to curves.** If $\lambda_1(X) \ge 2.6779329066$, just below the value for $K$,
   then the first eight eigenvalues of $X$ are nearly equal. Selberg's trace formula then forces $X$ to
   have nineteen closed geodesics shorter than 4.19 (Sections 2 to 4).
2. **From curves to coordinates.** A finite classification shows that these curves lie on $X$ as
   nineteen of the 21 shortest geodesics lie on $K$. Their lengths confine $X$ to a small box around $K$
   in Fenchel–Nielsen coordinates (Sections 5 to 8).
3. **From coordinates to $K$.** Near $K$ the first eigenvalue is strictly smaller than at $K$. Farther
   out in the box, one of the 21 curves becomes too short (Sections 9 to 12).

The comparison is formalized in Lean 4. The formal theorem takes published theorems, such as
uniformization and Selberg's trace formula, as explicit hypotheses, and the paper cites a source for
each. The paper has not been peer reviewed.

## Contents

| Path | What it is |
|---|---|
| `paper.pdf` | The paper |
| `lean/` | The Lean 4 proof |
| `code/` | Certificates and scripts that check the finite steps and the numbers in the paper |

## Lean

The main theorem is `Teichmuller.classical_maximum` in
[`lean/Klein/NSurface.lean`](lean/Klein/NSurface.lean):

```lean
theorem Teichmuller.classical_maximum {k : QuarticAnalysis} (t : Teichmuller k)
    {Y : Type} [MetricSpace Y] (w : 2.6779329066 ≤ first Y → ClassicalAt t.chart Y) :
    first Y ≤ first (Glued reference) ∧
    (first Y = first (Glued reference) ↔ Nonempty (Y ≃ᵢ Glued reference))
```

`Glued reference` is the Klein quartic, glued from eight right-angled hexagons. `first Y` is the first
eigenvalue of `Y`, and `≃ᵢ` means isometric.

### What it assumes

| Hypothesis | Classical results |
|---|---|
| `QuarticAnalysis` | The analysis of $K$: uniformization, eigenfunctions, Selberg's trace formula, a Sobolev inequality, Weyl's lemma, a potential equation, and Wolpert's formula at one crossing |
| `Teichmuller` | The deformations of $K$: lengths and twists as local coordinates, and the hyperbolic metric in each deformed conformal class |
| `ClassicalAt` | For a surface with a large first eigenvalue: uniformization, a tetrahedral pants decomposition, the trace formula, and standard facts on geodesics, cut surfaces and one-holed tori |

[`lean/HYPOTHESES.md`](lean/HYPOTHESES.md) describes every hypothesis, and Section 14.4 of the paper gives
the sources.

### Where to find each result

| In the paper | Lean declaration | File in `lean/Klein/` |
|---|---|---|
| Theorem 2 (main theorem) | `Teichmuller.classical_maximum` | `NSurface.lean` |
| Crossing equations (Section 2) | `FrameBundle.crossing` | `NCrossing.lean` |
| Systole bound (Section 3) | `Uniform.systole` | `NLeast.lean` |
| Marking (Section 6) | `marking` | `NMark.lean` |
| Bounds on the spectrum of $K$ (Section 9) | `Levels.spectrum` | `NSpectrum.lean` |
| The 21 shortest geodesics of $K$ | `short_list` | `NShort.lean` |
| The glued model is $K$ | `glued_quartic` | `NPlanar.lean` |
| Systole of $K$ | `klein_systole` | `NSystole.lean` |
| Wolpert's products for the 21 curves | `wolpert_all` | `NWolpert.lean` |
| Divergence theorem on a triangle | `chamberGauss` | `NGauss.lean` |

[`lean/MODULES.md`](lean/MODULES.md) describes the 138 modules that treat the geometry of the surfaces.

### How to build it

You need [elan](https://github.com/leanprover/elan). It installs Lean 4.19.0, the version in
`lean-toolchain`. From `lean/`:

```
lake exe cache get
lake build
lake env lean -s 65536 audit/Statements.lean
```

The first command downloads Mathlib v4.19.0 already compiled. The second compiles all 1,609 modules.
With Mathlib already built, this took about 35 minutes on an Apple M1 Pro with six threads. The third prints the main theorem, its hypotheses and its axioms. Its saved output is
[`lean/audit/Statements_output.txt`](lean/audit/Statements_output.txt).

The sources contain no `sorry` and declare no axioms. The theorem uses Lean's standard axioms and
`Lean.ofReduceBool`, because 65 finite computations are run as compiled code with `native_decide`.

## Code

Run from `code/` with Python 3 and a C++17 compiler. Install the packages with
`pip install -r requirements.txt`. Saved output is in `code/expected_output/`.

| Command | What it checks |
|---|---|
| `python verify_modes_and_lengths.py` | The polynomial certificates of Section 2, in exact arithmetic, and the constants of Sections 2, 3 and 5 |
| `python verify_trace_table.py` | The test functions for the trace formula in Section 3 |
| `python verify_torus_and_barrier.py` | The constants of Sections 4, 7 and 10 to 12 |
| `python verify_second_order.py` | The error estimates of Sections 10 and 11, from the (2,3,7) triangle group alone |
| `python verify_class_tests.py` | The two first-variation tests of Section 9, from the definitions in the paper |
| `(cd ball_arithmetic && python check.py 68)` | The same tests with rigorous error bounds |
| `c++ -std=c++17 -O3 -pthread graph_search.cpp -o graph_search && ./graph_search` | The exhaustive search of Section 5.4 |
| `python marking_search/regenerate.py` | The 1,160 labeled sets of Section 6, and the Lean files made from them |
| `bash box_certificate/check.sh` | The box certificate of Section 8, in integer arithmetic, with five negative tests |
| `python geometry/wolpert.py` and the other scripts in `geometry/` | The hexagon, frame and length formulas, on examples |

The exact checks are the polynomial certificates, the searches and the box certificate. The ball
arithmetic has rigorous error bounds. The other scripts use floating point without error bounds. They
check the text and are not part of the proof.
