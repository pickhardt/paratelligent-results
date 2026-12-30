import ZChanged

/-! # Square integrability in the moving metric -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

open Symmetry.Canonical ComplexColumn Symmetry.Projective Hurwitz DeckFrame
namespace Changed
variable {u : UpperUniformization} {g : ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

open Real
variable (s : ScalarInputs u g) {m : Faces → ℂ} {w f : KleinCurve → ℝ}

theorem grad_cont (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)
    (hw : smooth u w) (hf : smooth u f) : Continuous (grad s m w f) := by
  have v := originalGrad_cont s hf
  have z (x : Faces) : ((exp (w (u.placeMap x))*(1-‖m x‖^2):ℝ):ℂ) ≠ 0 := by
    have t : 0 < 1-‖m x‖^2 := by nlinarith only [sm x,norm_nonneg (m x)]
    exact_mod_cast (mul_pos (exp_pos (w (u.placeMap x))) t).ne'
  have c := (read_continuous hw).comp (cont_place u)
  exact (v.sub (hm.mul (Complex.continuous_conj.comp v))).div
    (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp c).mul
      (continuous_const.sub (hm.norm.pow 2)))) z

theorem member (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)
    (hw : smooth u w) (hf : smooth u f) :
    MemLp f 2 (volumeOn u m w) ∧ MemLp (grad s m w f) 2 (frames u m w) := by
  letI : CompactSpace KleinCurve := Projectivization.compact
  letI : IsFiniteMeasure (frames u m w) :=
    scaled_finite μ ((read_continuous hw).comp (cont_place u)) hm
  letI : IsFiniteMeasure (volumeOn u m w) := by unfold volumeOn; infer_instance
  exact ⟨(read_continuous hf).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (grad_cont s hm sm hw hf).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

#print axioms member
end Changed
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
