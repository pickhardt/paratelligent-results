import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.PartialHomeomorph
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-! # Globalizing a statement valid almost everywhere in each disk

We replace each exceptional set with its measurable null hull before
taking its image. Hence neither the predicate nor its image is required
to be measurable. Compactness then reduces the cover to finite unions.
-/
namespace Bolza.WeakRank
open Filter Topology MeasureTheory Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem global_of_null {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} {r : ℝ} {P : X → Prop}
    (cover : ∀ x, p x '' ball 0 r ∈ 𝓝 x)
    (transfer : ∀ x s, MeasurableSet s → s ⊆ ball 0 r → volume s = 0 → ν (p x '' s) = 0)
    (local_ae : ∀ x, ∀ᵐ z : ℂ, ‖z‖ < r → P (p x z)) : ∀ᵐ y ∂ν, P y := by
  let E := {y | ¬P y}
  have null : ν (univ ∩ E) = 0 := by
    apply (isCompact_univ : IsCompact (univ : Set X)).induction_on
      (p:=fun U => ν (U ∩ E) = 0)
    · simp
    · intro U V sub h
      exact measure_mono_null (inter_subset_inter_left E sub) h
    · intro U V hu hv
      rw [union_inter_distrib_right]
      exact measure_union_null hu hv
    · intro x _
      refine ⟨p x '' ball 0 r, mem_nhdsWithin_of_mem_nhds (cover x),?_⟩
      let B := {z : ℂ | ¬ (‖z‖ < r → P (p x z))}
      have n : volume B = 0 := ae_iff.mp (local_ae x)
      let T := toMeasurable volume B
      have m : volume T = 0 := (measure_toMeasurable (μ:=volume) B).trans n
      have h := transfer x (ball 0 r ∩ T)
        (measurableSet_ball.inter (measurableSet_toMeasurable _ _))
        inter_subset_left (measure_mono_null inter_subset_right m)
      apply measure_mono_null _ h
      rintro _ ⟨⟨z,hz,rfl⟩,bad⟩
      refine ⟨z,⟨hz,subset_toMeasurable volume B ?_⟩,rfl⟩
      exact fun q => bad (q (by simpa only [mem_ball,dist_zero_right] using hz))
  rw [univ_inter] at null
  exact ae_iff.mpr null

#print axioms global_of_null

theorem global_ae {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} {w : ℂ → ENNReal}
    (op : ∀ x, ∃ e : PartialHomeomorph ℂ X, 0 ∈ e.source ∧ ⇑e = p x)
    (center : ∀ x, p x 0 = x)
    (area : ∀ x s, MeasurableSet s → s ⊆ ball (0:ℂ) 1 → InjOn (p x) s →
      ν (p x '' s) = ∫⁻ z in s, w z)
    (inj : ∀ x, InjOn (p x) (closedBall 0 (Real.sqrt 0.41)))
    {P : X → Prop} (local_ae : ∀ x, ∀ᵐ z : ℂ, ‖z‖ < 0.001 → P (p x z)) :
    ∀ᵐ y ∂(ENNReal.ofReal (4 * Real.pi) • ν), P y := by
  apply Measure.ae_smul_measure
  refine global_of_null ?_ ?_ local_ae
  · intro x
    obtain ⟨e,src,eq⟩ := op x
    have n := e.image_mem_nhds src (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 0.001))
    rwa [eq,center] at n
  · intro x s hs sub null
    have r : (0.001 : ℝ) ≤ Real.sqrt 0.41 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have i := (inj x).mono (sub.trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall r)))
    rw [area x s hs (sub.trans (ball_subset_ball (by norm_num))) i,
      Measure.restrict_eq_zero.mpr null, lintegral_zero_measure]

#print axioms global_ae
end
end Bolza.WeakRank
