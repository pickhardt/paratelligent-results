# The Bolza surface uniquely maximizes the first Laplace eigenvalue in genus two

Jeff Pickhardt and Paratelligent Research Agent. December 29, 2026.

[The Bolza Surface Uniquely Maximizes the First Laplace Eigenvalue among Hyperbolic Surfaces of Genus Two](paper.pdf)

The Bolza surface $B$ is the hyperbolic surface of the curve $y^2 = x^5 - x$. The paper gives a
computer-assisted proof that, for every closed hyperbolic surface $X$ of genus two,

$$\lambda_1(X) \le \lambda_1(B) \approx 3.838887,$$

with equality only when $X$ is isometric to $B$. Here $\lambda_1$ is the first positive eigenvalue of
the Laplacian. So $B$ has the largest spectral gap in genus two, as had been conjectured.

(Also check out the companion result in genus three:
[the Klein quartic](../klein-quartic-maximizes-first-laplace-eigenvalue-genus-three/).)

There is also a stability estimate. If $\lambda_1(X) \ge 3.838886$, then $X$ is a harmonic
deformation of $B$ of $L^2$ norm $t < 0.032845$, and $\lambda_1(B) - \lambda_1(X) \ge 0.0648\,t^2$.

The proof has two halves that meet in the same coordinates:

1. **Localization.** Any surface with $\lambda_1(X) \ge 3.838886$ lies within $0.032845$ of $B$ (Sections 2 to 4).
2. **Local maximum.** Within that distance, $\lambda_1$ is strictly smaller than at $B$ (Sections 5 and 6).

**Status.** The comparison is formalized in Lean, conditionally on the classical theorems listed
below. The reason for leaving classical theorems is that they are the sort of thing a traditional paper would simply reference, and would be intensive projects to formalize in Lean. The paper has not been peer reviewed.

## Contents

| Path | What it is |
|---|---|
| `paper.pdf` | The paper |
| `lean/` | The Lean 4 proof |
| `code/` | Certificates, scripts that check them, and generators for the numerical data in Lean |

## Lean

The main theorem is `Bolza.Geo.bolza` in [`lean/Bolza/RTheorem.lean`](lean/Bolza/RTheorem.lean), and
the stability estimate is `Bolza.Geo.bolza_stability` in the same file:

```lean
theorem bolza (x : Moduli) :
    firstEigenvalue x ≤ firstEigenvalue Quintic.base.moduli ∧
    (firstEigenvalue x = firstEigenvalue Quintic.base.moduli ↔ x = Quintic.base.moduli)
```

`Moduli` is the space of genus-two curves and `Quintic.base` is $y^2 = x^5 - x$.

### What it assumes

The theorem takes these classical results as explicit hypotheses. They are not proved here.

| Hypothesis | Classical result |
|---|---|
| `DiskExistence`, `b`, `ob` | Uniformization by the hyperbolic disk |
| `sides` | The regular octagon model of $B$ |
| `ScalarResolution`, `u` | The spectral theorem for the Laplacian |
| `kernel` | The heat kernel on $B$ at time 7/20, as a sum over eigenfunctions and over deck translates |
| `MarkedPeriods.hom`, `paths`, `periods` | Symplectic homology bases and their periods |
| `MarkedPeriods.tests` | Riemann's bilinear relations |
| `MarkedPeriods.torelli` | Torelli's theorem in genus two |
| `MarkedPeriods.H` | Integrability of almost complex structures on surfaces |
| `MarkedPeriods.eh` | Ehresmann's theorem |

Section 7.2 of the paper states each one with a reference.

### Where to find each result

| In the paper | Lean declaration | File in `lean/Bolza/` |
|---|---|---|
| Theorem 1 | `Bolza.Geo.bolza` | `RTheorem.lean` |
| Theorem 5 (stability) | `Bolza.Geo.bolza_stability` | `RTheorem.lean` |
| Localization | `Bolza.Geo.UniformContours.from_uniformized` | `SeventeenPeriod.lean` |
| Local estimate | `Bolza.Quasi.Surface.Quadratics.ChartData.target_local`, `target_full` | `WTargets.lean` |
| Spectral enclosure | `Bolza.Geo.MarkedComparison.location` | `RGlobal.lean` |
| Crossing identity | `Bolza.Crossing.DiskOps.crossing` | `JDirect.lean` |
| Systole bound | `Bolza.Tube.first_neumann` | `SixteenMode.lean` |
| Systole bound | `Bolza.Tube.Centered.lower` | `SeventeenSystole.lean` |
| Period inversion | `Bolza.PeriodCore.invert`, `unique` | `Period.lean` |
| Period inversion | `Bolza.PeriodCore.tight` | `PeriodQuantitative.lean` |
| First variation | `Bolza.FirstTrial.directional` | `WDirectional.lean` |
| Constants of the local estimate | `Bolza.Paired.local_budget`, `full_budget` | `WImproved.lean` |

### How to build it

You need [elan](https://github.com/leanprover/elan). It installs Lean 4.19.0, the version in
`lean-toolchain`. From `lean/`:

```
lake exe cache get
lake build
lake env lean -s 65536 audit/Statements.lean
```

The first command downloads Mathlib v4.19.0 already compiled. The second compiles all 1,506 modules.
With Mathlib already built, the 1,506 modules took about 45 minutes on an Apple M1 Pro with five threads. The third prints the
hypotheses, the main theorems and their axioms. Its saved output is
[`lean/audit/Statements_output.txt`](lean/audit/Statements_output.txt).

An optional check replays the period theory in Lean's kernel from Mathlib alone, and confirms that
this part uses no native evaluation:

```
lake env lean -s 65536 --run audit/ReplayPeriod.lean modules.txt
```

### Verification record

On December 29, 2026 the project's verifier passed using previously compiled files. It matched the
sources and compiled files against their checksums, replayed the 64 most recent modules through the
kernel, and replayed 271 declarations of the period theory from Mathlib alone. The compiled files are
not included here because of their size (about 480 MB). On the same day all 1,506 modules in this folder were also rebuilt from source with
`lake build`, using an existing Mathlib build. The build finished without errors.

## Code

Run from `code/` with Python 3. Install the packages with `pip install -r requirements.txt`. Saved
output is in `code/expected_output/`.

| Script | What it does |
|---|---|
| `verify_certificates.py` | Checks the two spectral certificates, `variance.json` and `ball.json`, in exact arithmetic |
| `verify_constants_sections_2_5.py` | Recomputes the constants of Sections 2 to 5 |
| `verify_constants_section_6.py` | Recomputes the constants of Section 6 |
| `generate_sign_certificates.py` | Regenerates the Lean files for the spectral certificates |
| `generate_integral_program.py` | Regenerates the Lean files for the integrals on $B$ |

Except for exact checks of the certificates and two algebraic identities, the two constants scripts
use high-precision arithmetic without error bounds. They check the text and are not part of the proof.
The generators write to `code/generated/`, and their output is identical to the files in `lean/Bolza/`.

## Credits

The mode data in `code/bolza_certificates.json` are by Aditya Reddy Pullagurla, used under the MIT
license in [`code/PULLAGURLA-LICENSE.txt`](code/PULLAGURLA-LICENSE.txt).
