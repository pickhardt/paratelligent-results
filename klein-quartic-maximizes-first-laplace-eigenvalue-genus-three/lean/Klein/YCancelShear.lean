import YCancel

/-! # The global shear pairs trivially with a trace-free Hessian
A condition on the mixed entry of its local matrix suffices.
The diagonal term is arbitrary. The area factor sec²(t) cancels
the orthonormalization of the mixed component. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric ComplexColumn
variable {u : UpperUniformization} {g : ℝ}
open Set ComplexTest

def localMatrix (a : Axial) (diagonal offDiagonal : ℝ) : ℂ :=
  ((a.c:ℂ) + Complex.I * a.s)^2 * ⟨diagonal,a.sign * offDiagonal⟩

theorem localMatrix_pair (a : Axial) (t b c : ℝ) :
    2 * ⟪a.field t,localMatrix a b c⟫ = t * c := by
  have h := a.paired t ⟨-c,-b⟩
  simpa [Axial.harmonic,localMatrix] using h

def HasMixedEntry (u : UpperUniformization) (g : ℝ) (U : StripPoint → ℝ) (H : Faces → ℂ) : Prop :=
  ∀ᵐ p ∂rectangle (collar g), ∃ b : ℝ,
    H (shearChart u p) = localMatrix ((halfBand u g).fixed.axes p) b (orthogonalMixed U p)

variable (s : ScalarInputs u g) {U : StripPoint → ℝ} {H : Faces → ℂ}

theorem mixed_pairing (h : HasMixedEntry u g U H) :
    ∀ᵐ p ∂rectangle (collar g), (collar g).density p.2 ^ 2 *
      (2 * ⟪(shear s tube (halfBand u g).fixed).m (shearChart u p),H (shearChart u p)⟫) =
      _root_.deriv cutoff p.2 * mixedHessian U p := by
  have m : ∀ᵐ p ∂rectangle (collar g),
      (shear s tube (halfBand u g).fixed).m (shearChart u p) =
        ((halfBand u g).fixed.axes p).field (_root_.deriv cutoff p.2) :=
    (shear s tube (halfBand u g).fixed).localField (0 : Fin 1)
  filter_upwards [h,m,rectangle_ae g] with p hp e r
  obtain ⟨b,hb⟩ := hp
  rw [e,hb,localMatrix_pair,orthogonalMixed]
  have c := (cos_pos_rect r).ne'
  change (Real.cos p.2)⁻¹ ^ 2 * _ = _
  field_simp
  ring

theorem shear_annihilates (d : ContDiff ℝ 2 U) (k : Seam (collar g) U)
    (h : HasMixedEntry u g U H) :
    Integrable (fun x => ⟪(shear s tube (halfBand u g).fixed).m x,H x⟫) μ ∧
    productL μ (shear s tube (halfBand u g).fixed).m H = 0 := by
  let q := shear s tube (halfBand u g).fixed
  have i := mixed_integrable g d (cutoff_smooth.continuous_deriv (by norm_num))
  let F := fun x => 2 * ⟪q.m x,H x⟫
  have a := (halfBand u g).area.real_pullback F _ i (mixed_pairing s h)
  have o : ∀ᵐ x ∂μ, x ∉ (halfBand u g).area.region → F x = 0 := by
    filter_upwards [q.outside] with x hx
    intro j
    have n : x ∉ ⋃ l, (q.strip l).region := by
      rintro z
      obtain ⟨l,hl⟩ := mem_iUnion.mp z
      exact j hl
    simp [F,hx n]
  constructor
  · refine ((a.1.integrable_indicator (halfBand u g).area.measurable).const_mul (1/2:ℝ)).congr ?_
    filter_upwards [o] with x hx
    by_cases e : x ∈ (halfBand u g).area.region
    · rw [Set.indicator_of_mem e]
      change (1/2:ℝ) * (2 * ⟪q.m x,H x⟫) = ⟪q.m x,H x⟫
      ring
    · rw [Set.indicator_of_not_mem e,mul_zero]
      exact ((mul_eq_zero.mp (hx e)).resolve_left (by norm_num)).symm
  apply (mul_eq_zero.mp (show 2 * productL μ q.m H = 0 from ?_)).resolve_left (by norm_num)
  rw [productL,←integral_const_mul,←setIntegral_eq_integral_of_ae_compl_eq_zero o,a.2]
  exact mixed_cancel d k (cutoff_smooth.continuous_deriv (by norm_num))

#print axioms localMatrix_pair
#print axioms mixed_pairing
#print axioms shear_annihilates
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
