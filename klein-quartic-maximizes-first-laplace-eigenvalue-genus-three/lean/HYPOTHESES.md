# The classical facts used as hypotheses

`Teichmuller.classical_maximum` (in `Klein/NSurface.lean`) takes published theorems as explicit
hypotheses. This page describes each one and names its file in `Klein/`. Section 14.4 of the paper
gives the sources.

In the theorem a surface is a metric space `Y`, and `first Y` is the infimum of the Rayleigh quotient
over Lipschitz functions of mean zero for Hausdorff measure. `Glued reference` is the Klein quartic,
glued from eight right-angled hexagons.

## The Klein quartic: `QuarticAnalysis`

| Name | File | Statement |
|---|---|---|
| `QuarticSpectrum` | `NQuartic` | Uniformization of the quartic, an orthonormal basis of eigenfunctions with three derivatives whose least positive eigenvalue is the Rayleigh infimum, the list of primitive closed geodesics, Selberg's trace formula, and a Sobolev inequality |
| `WeylLemma` | `NTensorLaw` | A square integrable trace-free tensor orthogonal to every strain is holomorphic |
| `PotentialExists` | `NElliptic` | The equation $(2+\Delta)Z=\sum_i\delta_{\gamma_i}$ for the 21 shortest curves has a Lipschitz weak solution. Here $\Delta\ge0$ |
| `WolpertCrossing` | `NElliptic` | Wolpert's formula for two of these curves that cross once at a known angle |

## Its deformations: `Teichmuller`

| Name | File | Statement |
|---|---|---|
| `LocalCoordinates` | `AChart` | The six lengths and six twists are smooth local coordinates in the deformation parameter |
| `Realized` | `PVComparison`, `URealized` | For norms up to 0.065, the glued metric is the hyperbolic metric of the deformed conformal class |
| `Uniformized` | `NElliptic` | For norms from 0.065 to 0.14, the curvature equation has a Lipschitz weak solution, and the holonomy of its metric is that of the marked surface |

## A surface with first eigenvalue at least 2.6779329066: `ClassicalAt`

The surface is a tetrahedral gluing of four pairs of pants, and the quotient of the hyperbolic plane by
a group of orientation-preserving Lorentz maps (`SurfaceGroup`).

| Name | File | Statement |
|---|---|---|
| `Uniform` | `NUniform` | The surface is the quotient of the hyperbolic plane by the group, locally isometrically |
| `GenusThree` | `NEnergy` | The group is discrete and cocompact, with area 8π |
| `Geodesics` | `NFuchs` | Every nontrivial element is conjugate to a power of a primitive translation, centralizers are cyclic, and finitely many lengths lie below any bound |
| `Homology` | `NFuchs` | A homomorphism to ℤ⁶ in which the intersection form counts signed crossings |
| `StandardTrace` | `GSTrace` | Selberg's trace formula |
| `FrameBundle` | `NCrossing` | The raising, lowering and weight operators on the frame bundle, an invariant measure, three orthonormal holomorphic one-forms, and Parseval's identity for the eigenfunctions |
| `CutPieces` | `NFilled` | The complement of disjoint simple closed geodesics is a finite union of connected open pieces, with the areas given by Gauss and Bonnet |
| `Surround` | `NFilled` | The boundary circuits of a neighborhood of three curves have disjoint or equal geodesics, and the piece containing the curves has genus one |
| `Outline` | `NOutline` | A contractible boundary circuit with six edges has at most the area of the regular hexagon of the same perimeter. An essential circuit is freely homotopic to a simple closed geodesic |
| `TorusFacts` | `NSurface` | The group of a one-holed torus is free on two elements of intersection number one. Two simple closed curves that cross once form a basis |
| `TorusBasis` | `NBasis` | Conversely, a basis is represented by two simple closed geodesics that cross once |
| `PantsRelations` | `NMark` | In each of the four pairs of pants the three boundary loops have product one |
| `LengthsAndTwists` | `NMark` | A surface is determined by its six lengths and six twists (Fenchel and Nielsen) |
| `GluedGroup` | `NMark` | The covering group is presented by the pairs of pants and the crossings of the cuffs (van Kampen) |
| `FormUpToSign` | `NMirror` | Automorphisms of a surface group preserve the intersection form up to sign |

These records are arguments of the theorem, not Lean axioms, so `#print axioms` does not list them.
Lean does not construct an instance of them for an actual surface. That they exist is the content of
the cited theorems. The frame bundle enters only through the list of eigenvalues.

## Hand check of the statements

To test that these records say what the classical theorems say, an AI agent rederived the following
points on paper. No false statement and no conflict of conventions was found.

* For a harmonic coefficient $m$, the metric $|\omega+m\bar\omega|^2$ has curvature form $-dA$, as the
  curvature equation in `Uniformized` needs.
* `Uniformized` and `Realized` use the same coefficient for the same parameter, including its phase and
  the charts that reverse orientation.
* The factor 2 in `WolpertCrossing` is right for the $L^2$ norm used.
* The trace formula has the factor for unoriented geodesics, and the frame bundle has the relations of
  $\mathfrak{sl}_2$ with one-forms in weight one.
* Three curves that cross pairwise once have a neighborhood of genus one with three boundary circuits.

The paper gives short proofs of `WeylLemma` and `PotentialExists`. The hand check did not cover the
Sobolev inequality or the last four rows of the table above. It is not an expert review.
