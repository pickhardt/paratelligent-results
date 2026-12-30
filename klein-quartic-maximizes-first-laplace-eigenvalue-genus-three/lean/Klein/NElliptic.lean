import NWolpert
import NPotential

/-! # Deformations from existence theorems
A deformation of the quartic needs three cited facts: a Lipschitz weak solution of the
curvature equation in the deformed conformal class whose metric is developed on the
hyperbolic plane, a Lipschitz weak solution of (2-Δ)Z = arclength of the 21 curves, and
Wolpert's formula for one pair of curves. Boundedness, truncations, uniqueness, symmetry
and the derivatives along normals are proved. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set Filter
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Tiles.Triangulation.Standard.MirrorCut Klein.Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability.Symmetry.Canonical Klein.Stability.ComplexTest Klein.Stability.ComplexColumn Klein.Stability.Symmetry.Fano Klein.Stability.Symmetry.Projective
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable {u : UpperUniformization} {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)
  {g : ℝ} (s : ScalarInputs u g)

/-- The weak form of the equation of curvature -1 for the metric e^{2v}|ω + m ω̄|², where
`m` is the harmonic Beltrami coefficient in the direction `seed`. -/
def Curvature (seed : SixVector) (v : KleinCurve → ℝ) : Prop := ∀ f, Lip u f →
  (∫ p, pairing (evaluate (surfaceRow s ref p) seed) (grad (u := u) ref v p) (grad (u := u) ref f p) ∂u.area) +
    (∫ p, reaction (‖evaluate (surfaceRow s ref p) seed‖^2) (v p) * f p ∂u.area) = 0

/-- Existence for the equation (2-Δ)Z = arclength of the 21 curves (Lax and Milgram, with
the regularity theory of a single layer potential). -/
def PotentialExists : Prop := ∃ Z : KleinCurve → ℝ, Lip u Z ∧ Potential (u := u) ref Z

/-- Wolpert's formula for the first two curves, which cross once. -/
def WolpertCrossing : Prop :=
  |symplectic (curveGradient ref s 0) (curveGradient ref s 1)| = |2*triangleAngle L|

/-- The hyperbolic metric in the conformal class of the Beltrami coefficient `seed`
(uniformization). Its developing maps along the 21 curves have the holonomy of the marked
surface with coordinates `p`. -/
def Uniformized (seed : SixVector) (p : ↥Klein.CuffDomain) : Prop :=
  ∃ v : KleinCurve → ℝ, Lip u v ∧ Curvature ref s seed v ∧ ∀ i : Fin 21, Nonempty (Developed
    (fun z => pulled u (curveFrame ref i) (mixed s seed) z)
    (fun z => v (coverMap u (curveFrame ref i • z))) L p)

/-- All fields of a deformation from Lipschitz weak solutions. -/
def solutionsOf {seed : SixVector} {v Z : KleinCurve → ℝ} (hv : Lip u v) (cv : Curvature ref s seed v)
    (hZ : Lip u Z) (cZ : Potential (u := u) ref Z) : Solutions ref s seed where
  v := v
  dv := grad (u := u) ref v
  Z := Z
  dZ := grad (u := u) ref Z
  continuous := ⟨hv.continuous,hZ.continuous⟩
  measurable := ⟨grad_measurable ref v,grad_measurable ref Z⟩
  bounded := by
    obtain ⟨A,hA⟩ := hv.bounded ref
    obtain ⟨B,hB⟩ := hZ.bounded ref
    exact ⟨max A B,fun p => ⟨(hA p).trans (le_max_left _ _),(hB p).trans (le_max_right _ _)⟩⟩
  Test f df := Lip u f ∧ df = grad (u := u) ref f
  test_one := ⟨Lip.const 1,funext fun p => (grad_const ref 1 p).symm⟩
  test_v := ⟨hv,rfl⟩
  test_Z := ⟨hZ,rfl⟩
  test_below c := ⟨hv.below c,funext fun p => (grad_below ref hv c p).symm⟩
  test_above c := ⟨hv.above c,funext fun p => (grad_above ref hv c p).symm⟩
  test_neg := by
    have a := hZ.below 0
    have b := grad_below ref hZ 0
    simp only [zero_sub] at a b
    exact ⟨a,funext fun p => (b p).symm⟩
  curvature := by rintro f _ ⟨hf,rfl⟩; exact cv f hf
  potential := by
    rintro f _ ⟨hf,rfl⟩
    rw [←cZ f hf,Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [lifts_fin]; rfl
  right _ _ := hZ.normal ref _ (.inl rfl)
  left _ _ := hZ.normal ref _ (.inr rfl)
  invariant k p := congrFun (potential_invariant ref hZ cZ k) p
  invariant_slope k := Eventually.of_forall fun p => potential_slope ref hZ cZ k p

theorem Uniformized.deformation {seed : SixVector} {p : ↥Klein.CuffDomain} (h : Uniformized ref s seed p) {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 0.14) (n : sqSize seed = t^2) (Z : PotentialExists (u := u) ref) (W : WolpertCrossing ref s) :
    Nonempty (QuarticDeformation ref s t p) := by
  obtain ⟨v,hv,cv,d⟩ := h
  obtain ⟨Z,hZ,cZ⟩ := Z
  exact ⟨{ seed := seed
           small := ht
           norm := n
           solutions := solutionsOf ref s hv cv hZ cZ
           crossing := W
           developed := d }⟩

#print axioms Uniformized.deformation
end
end Klein.Core.Cylinder
