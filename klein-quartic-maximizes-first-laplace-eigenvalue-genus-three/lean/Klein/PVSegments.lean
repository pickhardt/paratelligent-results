import CSSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! The chain rule along minimizing segments gives the upper slope,
without an assumption identifying weak and classical gradients. -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]
variable {u w : X → ℝ}
structure Along (u w : X → ℝ) : Prop where
  norm : ∀ x, 0 ≤ w x
  cont : Continuous w
  segment : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ContinuousOn (u ∘ γ) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, dist x (γ t) ≤ dist x y ∧
      ∃ d : ℝ, HasDerivAt (u ∘ γ) d t ∧ |d| ≤ w (γ t) * dist x y

namespace Along
variable (h : Along u w)
include h
theorem witness (x y : X) :
    ∃ z : X, dist x z ≤ dist x y ∧ dist (u x) (u y) ≤ w z * dist x y := by
  obtain ⟨γ,a,b,c,l⟩ := h.segment x y
  have d : DifferentiableOn ℝ (u ∘ γ) (Ioo (0:ℝ) 1) := by
    intro t ht
    obtain ⟨_,k,_⟩ := (l t ht).2
    exact k.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope (u ∘ γ) zero_lt_one c d
  obtain ⟨s,m,v,q⟩ := l t ht
  refine ⟨γ t,s,?_⟩
  rw [v.deriv,Function.comp_apply,Function.comp_apply,b,a,sub_zero,div_one] at e
  rw [dist_comm,Real.dist_eq,←e]
  exact q

theorem local_bound (x : X) : slope u x ≤ w x := by
  by_contra! hh
  obtain ⟨b,hb,lt⟩ := exists_between hh
  apply (not_le.mpr lt)
  obtain ⟨r,p,j⟩ := Metric.mem_nhds_iff.mp (h.cont.continuousAt.preimage_mem_nhds
    (gt_mem_nhds hb))
  apply csInf_le (bounds_below u x)
  refine ⟨(h.norm x).trans hb.le,r,p,?_⟩
  intro y hy
  obtain ⟨z,d,q⟩ := h.witness x y
  have t : w z < b := j (by rw [mem_ball,dist_comm];exact d.trans_lt hy)
  exact q.trans (mul_le_mul_of_nonneg_right t.le dist_nonneg)

theorem lip [CompactSpace X] : ∃ k : ℝ≥0, LipschitzWith k u := by
  obtain ⟨M,hM⟩ := (isCompact_range h.cont).bddAbove
  refine ⟨⟨max M 0,le_max_right _ _⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  obtain ⟨z,_,q⟩ := h.witness x y
  exact q.trans (mul_le_mul_of_nonneg_right ((hM (mem_range_self z)).trans
    (le_max_left _ _)) dist_nonneg)

#print axioms local_bound
end Along
end
end Klein.Hexagonal.Poisson
