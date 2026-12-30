# The geometric modules

The 1,609 modules in `Klein/` have flat names. `modules.txt` lists them in dependency order. The 138
modules below, whose names start with `N`, derive the geometry of the surfaces from the classical facts in
[`HYPOTHESES.md`](HYPOTHESES.md). The other 1,471 contain the certificates, the estimates and the
comparison theorem that they feed.

| File | Content |
|---|---|
| `NLine`, `NTile` | Distance between lines; how a geodesic leaves a right-angled hexagon |
| `NWalk` | `World.arrive`: a geodesic shorter than 4.19 ends on the predicted cuff lift |
| `NAltitude`, `NFamily` | Constants from the cuff lengths; the orbit of two hexagons |
| `NHex` | `Hexagon` and `Hexagon.slides` (the arc statement) |
| `NCut` | `HexCharts.normal`: the marked normal form from hexagons |
| `NRoll`, `NShape` | Translations as products of seam reflections; `Hex.shape`: the hexagon from the relation |
| `NAxis` | `Axis.deck`: a deck translation along a lifted cuff in terms of its unit normal |
| `NApart` | `Tile.Ok.empty`: no separated line enters a hexagon |
| `NLoop` | `spread`: distinct lifts of short cuffs are a definite distance apart |
| `NCollar` | `piece_continuous`: the number of the complementary piece is locally constant off the cuffs; `collar_away`: a collar of a lifted cuff meets no other cuff |
| `NSides` | `sides`: the two sides of a lifted cuff carry the labels of its two banks |
| `NVertex` | `cell_vertex`: the four pieces of the cut are the four vertices of the reference graph |
| `NCross` | `crossing_side`: the sign of a crossing decides which side of the cuff is entered |
| `NBanks`, `NOrient` | `Labels.banks`: one global reversal gives the prescribed labels before and after every crossing |
| `NPants` | `Loop.hexagon`: every field of `Hexagon`, from the relation and a label condition beyond the first cuff |
| `NSeparate` | `Labels.beyond`: that label condition, from the cut |
| `NMatrix`, `NFrames` | The covering group as 2×2 matrices up to sign; `Walk.panels`: frames from points and normals |
| `NTriple`, `NPant` | `Loop.pant`: lifts, feet, seams and boundary translations of a pair of pants, with fixed handedness |
| `NGlue`, `NCircuit` | `lands`: the measured twist of a cuff; `circuit`: the frames of all seven circuits |
| `NAssembly` | `pantsCut`: frames, lengths and all loop relations together |
| `NMirror` | `reflected`: the reflection as an explicit automorphism of the covering group |
| `NMark` | `marking`: the marked normal form from the four classical facts of the marking step |
| `NFinal` | `Quartic.maximum_of_textbook`: the maximum from the four facts of the marking step |
| `NFourier`, `NFlat` | `Quadratic.flat`: Parseval and the transport equation on a collar, from a holomorphic quadratic differential |
| `NDeform` | `HarmonicDeformation`: the deformation data stated with quadratic differentials |
| `NTrace` | `Slope.trace`: the potential on the parallels of a curve satisfies the weak equation used in the collar estimate |
| `NTurn` | `turn_preserving`: a shift or reversal of a closed curve preserves arclength |
| `NRotate` | `Rotation.action`: the 168 rotations act on the tangent space by explicit matrices, with the character counts proved |
| `NWeak` | `WeakDeformation.toDeformation`: the energy inequalities, integral identities, maximum principle, integrability, symmetry averages and group tables, from two weak equations and 168 maps of the surface |
| `NFrame` | `FrameDeformation.toDeformation`: the length gradients, their norms and their equivariance, from six orthonormal quadratic differentials and Wolpert's formula |
| `NHolonomy` | `axis`, `Axis.dilate`: a hyperbolic matrix is a dilation in a suitable half-plane coordinate |
| `NDevelop` | `Developed.period`: the period data of a deformed curve, from the developing map of the deformed metric and the trace of its holonomy |
| `NSymmetry` | `motion_measure`, `motion_mul`, `deck_systole`: the 336 symmetries of the quartic as area-preserving maps, and the systole of its deck group, given the uniformizing map from the disk |
| `NDeck`, `NArea`, `NLift` | `deck_systolic`, `cover_area`, `axisLift`: the quartic covered by the half-plane, its area, and the covering along a closed geodesic |
| `NPlane`, `NGlide`, `NCurves` | `symmetry_curves`, `curveLift`: the 21 shortest curves, and their permutation by the 336 symmetries with the sign of every crossing |
| `NSection`, `NForms`, `NQuad` | `row_unitary`, `row_centered`, `row_motion`: six orthonormal quadratic differentials on the quartic, their bounds and their transformation |
| `NPath` | `path_motion`, `along_motion`: the exact transformation law, and the values along the curves |
| `NKlein` | `Solutions.fields`: all geometric fields of a deformation, leaving only the solutions of two elliptic equations |
| `NWolpert` | `wolpert_all`: the 21×21 matrix of Wolpert products from its value at one crossing; `QuarticDeformation.develop` |
| `NQuartic` | `QuarticModel.maximum`: the maximum with the deformations constructed as above |
| `NFuchs` | `Geodesics.family`, `Homology.deck`, `Homology.frames`: the covering plane, closed geodesics, deck group, frames and topology of a competitor, from a discrete group of Lorentz maps |
| `NMeasure` | `domain_exists`, `Closed.area_law`: a Borel fundamental domain, and hyperbolic area on the quotient |
| `NEnergy` | `GenusThree.gap`, `areaForm`, `pairing`: the Dirichlet form on locally Lipschitz functions, and its spectral gap |
| `NFermi`, `NProfile`, `NTube` | Coordinates along a closed geodesic; `single_tame`: tube functions are locally Lipschitz |
| `NUnfold`, `NSteklov`, `NPull` | `pullback`: integration by parts for tube functions against any test function |
| `NGradient` | `localForm`: the squared gradient is local and satisfies the chain rule |
| `NHandle` | `TorusGroup.data`: the holonomy in SL₂(ℝ), frames and loops of a one-holed torus, from the stabilizer of a lifted copy |
| `NHaar` | `Half.area_haar`: Hausdorff measure of the hyperbolic plane is a constant multiple of area, by uniqueness of Haar measure |
| `NUniform` | `Uniform`, `area_hausdorff`: a metric surface uniformized by a group, and its Hausdorff measure |
| `NSlope` | `slope_gradient`, `lipschitz_of_tame`: the pointwise Lipschitz constant is the length of the gradient |
| `NEigen` | `Uniform.first_eq`: the metric definition of the first eigenvalue agrees with that of the Dirichlet form on the quotient |
| `NCompetitor` | `QuarticModel.group_maximum`: the maximum with every competitor given by its group |
| `NGrad`, `NLip` | `grad_lift`, `grad_below`, `Lip.ae`: Lipschitz functions on the quartic and their gradients, their truncations, and their transformation under the symmetries |
| `NPotential` | `potential_unique`, `potential_invariant`, `Lip.normal`: the potential of the 21 curves is unique, hence symmetric, and has derivatives along normals |
| `NElliptic` | `Uniformized.deformation`: a deformation from existence theorems for two equations and Wolpert's formula |
| `NDirect` | `Teichmuller.maximum`: the maximum for the metric definition of the first eigenvalue |
| `NHigh`, `NFeet` | `gap_lipschitz`, `star_gap`, `Colour.unit`: the distance to disjoint closed geodesics is attained and Lipschitz with unit gradient, and a normal ray has no other nearest foot until it is stopped |
| `NRays`, `NStop`, `NNormal` | `rays_area`, `Colour.normals`: area in normal coordinates, stopping times, and the normal data of a two-coloured surface |
| `NPieces`, `NColour` | `Pieces`, `Pieces.normals`: the pieces of the cut surface as in the classification of surfaces, their adjacency along the curves, and the areas of two colours by Gauss-Bonnet |
| `NZone` | `Pieces.zone_exists`: every piece lifts to a connected bounded set in the plane |
| `NLines`, `NWind` | `climb_axis`, `climb_homology`: the signed number of lifted lines crossed is the intersection number in homology |
| `NLevels` | `Pieces.cutSurface`: `CutSurface`, with its patches, potentials and normal data, constructed from `Pieces` |
| `NReduced` | `Teichmuller.surface_maximum`: the maximum for surfaces cut into `Pieces` |
| `NTriangle` | `triangle_fan`: a contractible triangle of arcs has angle sum at most π, from the law of cosines for angles |
| `NPolygon` | `lifts_exist`: a closed chain of arcs with nontrivial word lifts to a polygon that is invariant under a translation |
| `NInner` | `inner_short`, `inner_long`: the geodesic of an essential boundary circuit lies on the inner side of each of its edges, also when the three curves pass through one point. No hypotheses beyond the three simple curves that cross pairwise once |
| `NOutline` | `Outline`: the classical facts on the boundary circuits of a neighbourhood of three curves, and the polygon data derived from them |
| `NBracket` | `Operators.inner_bracket`, `paired_eq`: the inner product of two Rankin-Cohen brackets of holomorphic one-forms as a polynomial in the Laplacian, by integration by parts |
| `NCrossing` | `FrameBundle.crossing`: the crossing equations from the operators on the frame bundle and the spectral theorem |
| `NKernel` | `CurveData.recover`: the comparison from a neighbourhood of three curves (`Kernel`) |
| `NBasis` | `TorusBasis.pairs`: the matrix pairs for the length of the boundary of a one-holed torus, from its free group |
| `NFilled` | `Surround.kernel`: that neighbourhood constructed as the piece of a cut surface that contains the curves |
| `NSweep` | `near_cap`, `near_ratio`: the area within distance t of a simple closed geodesic of length L is at most 2L sinh t, and its quotient by sinh t does not increase |
| `NLeast` | `Uniform.systole`: if the first eigenvalue is at least 2.677930, the shortest geodesic is longer than 3.92932. No volume bound is assumed |
| `NSurface` | `Teichmuller.classical_maximum`: the maximum with `CutPieces`, `Surround`, `Outline`, `TorusFacts` and `TorusBasis`. This is the main theorem |
| `NOrder` | The quartic's group in exact arithmetic over ℤ[2cos(2π/7)]: the cuffs, seams, edges and twists of the glued model |
| `NPatch`, `NChart` | `Fit.follows`: a placement of the hexagons in the plane that respects all gluings gives a local isometry |
| `NOnce` | `Fit.uniform`: such a placement is a uniformization if one point is covered once |
| `NAdjoint` | `quartic`, `quartic_gap`: the quartic's group acting on the hyperboloid, and its least displacement |
| `NPose`, `NFit`, `NMatch` | `fit`: the placement of the eight hexagons, checked against the exact tables |
| `NPlanar` | `glued_quartic`: `Glued reference` is the hyperbolic plane modulo the quartic's group. No hypotheses |
| `NSystole` | `quartic_covering`, `klein_systole`: the plane covers the glued model, and its systole is at least 8 arcosh(1/2 + cos(2π/7)). No hypotheses |
| `NClosed` | `quartic_closed`, `translations`, `glued_first`: the quartic's group is discrete, cocompact and consists of translations, and the first eigenvalue of the glued model is that of the quotient. No hypotheses |
| `NStokes`, `NCalculus` | `stokes_cut`: the divergence theorem on the quartic, from that on one triangle; divergence, curl and pairing of one-forms commute with conformal charts |
| `NBochner`, `NGlobal` | `bochner_integral`: Bochner's formula for vector fields on the quartic |
| `NJets`, `NLaws` | `closing`: the first jets of invariant fields, and the integral laws on their closure in L² |
| `NCurvature` | `gradient_law`: Bochner's formula for the gradients of eigenfunctions |
| `NNielsen` | `nielsen_pairs`, `nielsen_inner`: free groups of finite rank are Hopfian; an automorphism of the free group of rank two that is trivial on the abelianization is inner |
| `NExact`, `NTally` | Three test functions for the trace formula; `low_count`, `middle_count`, `first_le`: fewer than 6 eigenvalues up to 2.575, fewer than 12 from 2.575 to 5.5, one below 2.7084 |
| `NConjugate`, `NDescent`, `NCensus`, `NClasses` | `classify`, `distinct`: the elements of least trace in the group of the quartic form 21 conjugacy classes, up to inversion |
| `NShort` | `short_list`: the quartic has exactly 21 shortest primitive geodesics, of length 8 arcosh(1/2 + cos(2π/7)), and all others are longer than 5.2 |
| `NSpin` | `rigid`: in dimension at most 5, an operator with seventh power one that is conjugate to its cube is the identity |
| `NPoincare`, `NChamber` | `neumann`, `dirichlet`: Rayleigh quotients on one (2,3,7) triangle are at least 10, for mean zero and for zero values on the longer leg |
| `NRepeat` | `six`: every eigenvalue of the quartic between 0 and 10 has multiplicity at least 6 |
| `NCone`, `NGauss` | `Cone.flux`, `chamberGauss`: the divergence theorem on a cone over a curve, and on the (2,3,7) triangle |
| `NSpectrum` | `Levels.spectrum`: the eigenvalue bounds for the quartic |
| `NCore`, `NComponent` | `core`, `component`: the space of vector fields, and the jets of the vector modes |
| `NTensor`, `NTensorLaw` | `tensor_law`: the divergence theorem for trace-free tensors; `Regularity.foundation`: all of `Foundation` from two regularity facts |
| `NModel` | `model_presentation`: the presentation of the glued model from its systole; `Model.maximum`: the maximum for that model |
| `NCharts` | `read_labels`, `LoopCharts.normal`: the marked normal form from loop relations |
