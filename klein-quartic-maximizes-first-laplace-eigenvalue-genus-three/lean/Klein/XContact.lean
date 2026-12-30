import XTravel
import XMotion
import XWalk
/-! A contact between two lifted geodesics determines their continuation.
The deck element is locally constant and the two disk motions are
determined by their values and first derivatives in one direction. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

theorem motion_d (p : Motion) {x : ℂ} (h : ‖x‖ < 1) :
    DifferentiableAt ℝ p.atZ x := (p.jac h).differentiableAt.restrictScalars ℝ

theorem contact (p q : Motion) (t : ℝ) (w : ℝ → ℂ) {v : ℂ}
    (e : w t = p.atZ (axisCurve t))
    (d : HasDerivAt w v t)
    (r : HasDerivAt (p.atZ ∘ axisCurve) v t)
    (c : ∀ y, Related gamma (w y) (q.atZ (axisCurve y))) :
    ∃ k ∈ gamma, k.comp p = q := by
  have h : ‖axisCurve t‖ < 1 := W_inside _
  have h₁ : ‖w t‖ < 1 := e.symm ▸ p.maps h
  have b := (motion_d q h).comp t (axis_d t)
  obtain ⟨k,hk,l⟩ := local_deck d.continuousAt b.continuousAt h₁ (q.maps h)
    (Filter.Eventually.of_forall c)
  refine ⟨k,hk,motion_eq _ _ h ?_ (v:=_root_.deriv axisCurve t) (W_nonzero _) ?_⟩
  · rw [Motion.comp_apply _ _ h,← e]
    exact l.self_of_nhds
  · have u : HasDerivAt (q.atZ ∘ axisCurve) (fderiv ℝ k.atZ (w t) v) t :=
      ((motion_d k h₁).hasFDerivAt.comp_hasDerivAt t d).congr_of_eventuallyEq
        (Filter.EventuallyEq.symm l)
    have u' : HasDerivAt ((k.comp p).atZ ∘ axisCurve) (fderiv ℝ k.atZ (w t) v) t := by
      rw [e]
      apply ((motion_d k (p.maps h)).hasFDerivAt.comp_hasDerivAt t r).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun y => k.comp_apply p (W_inside (y,0))
    exact (((motion_d (k.comp p) h).hasFDerivAt.comp_hasDerivAt t
      (axis_d t).hasDerivAt).unique u').trans (u.unique
      ((motion_d q h).hasFDerivAt.comp_hasDerivAt t (axis_d t).hasDerivAt))

theorem all_chart (n : ℕ) (hn : n ≤ 18) {z : ℂ} (h : ‖z‖ < 1) :
    (chartMotion n).atZ z = place (pathFace n) z := by
  rcases hn.eq_or_lt with rfl|l
  · have a : pathFace 18 = pathFace 0 := by decide +kernel
    unfold chartMotion
    rw [a]
    exact chartMotion_apply 0 (by decide) h
  · exact chartMotion_apply n l h

#print axioms contact
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
