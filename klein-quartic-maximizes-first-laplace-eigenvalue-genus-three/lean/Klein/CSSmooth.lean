import CSFirst
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Comparison with the classical derivative in normal coordinates

A chart needs to preserve distances from its center only. In particular no
pairwise local isometry to Euclidean space is assumed.
-/
namespace Klein.Hexagonal
open Set Metric Filter MeasureTheory Topology Asymptotics
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
  {x : X} {φ : E → X} {f : X → ℝ} {D : E →L[ℝ] ℝ}

structure Radial (x : X) (φ : E → X) where
  center : φ 0 = x
  radius : ℝ
  positive : 0 < radius
  distance : ∀ v, ‖v‖ < radius → dist (φ v) x = ‖v‖
  covers : ∀ y, dist y x < radius → ∃ v, ‖v‖ < radius ∧ φ v = y

namespace Radial
variable (a : Radial x φ) (h : HasFDerivAt (f ∘ φ) D 0)
include a h

theorem lower {s : ℝ} (hs : s ∈ bounds f x) : ‖D‖ ≤ s := by
  obtain ⟨p,r,u,v⟩ := hs
  apply h.le_of_lip' p
  filter_upwards [ball_mem_nhds (0:E) (lt_min a.positive u)] with z hz
  rw [mem_ball,dist_zero_right] at hz
  obtain ⟨t,b⟩ := lt_min_iff.mp hz
  have d : dist x (φ z) = ‖z‖ := (dist_comm _ _).trans (a.distance z t)
  rw [Function.comp_apply,Function.comp_apply,a.center,sub_zero,←dist_eq_norm,dist_comm,←d]
  exact v _ (d.trans_lt b)

theorem upper {ε : ℝ} (p : 0 < ε) : ‖D‖ + ε ∈ bounds f x := by
  have est := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp h) p
  obtain ⟨r,hr,t⟩ := Metric.eventually_nhds_iff.mp est
  refine ⟨add_nonneg (norm_nonneg _) p.le, min a.radius r, lt_min a.positive hr, ?_⟩
  intro y hy
  rw [dist_comm] at hy
  obtain ⟨v,hv,rfl⟩ := a.covers y (lt_min_iff.mp hy).1
  rw [a.distance _ hv] at hy
  have l := t (show dist v 0 < r by rw [dist_zero_right]; exact (lt_min_iff.mp hy).2)
  simp only [zero_add,Function.comp_apply,a.center] at l
  rw [dist_comm x, a.distance _ hv,dist_comm, dist_eq_norm, add_mul]
  calc
    _ ≤ ‖D v‖ + ‖f (φ v) - f x - D v‖ := by
      rw [norm_sub_rev (f (φ v) - f x)]
      exact norm_le_insert _ _
    _ ≤ _ := add_le_add (D.le_opNorm _) l

theorem slope_eq : slope f x = ‖D‖ := by
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun _ p =>
      csInf_le (bounds_below f x) (a.upper h p)
  · exact le_csInf ⟨_,a.upper h one_pos⟩ (fun _ u => a.lower h u)

end Radial

/-- A field of differentials in normal coordinates computes the intrinsic
energy. Only almost-everywhere differentiability is needed. -/
theorem energy_eq [MeasurableSpace X] [BorelSpace X]
    {coords : X → E → X} {L : X → E →L[ℝ] ℝ}
    (charts : ∀ᵐ x ∂μH[2], Nonempty (Radial x (coords x)) ∧
      HasFDerivAt (f ∘ coords x) (L x) 0) :
    (∫ x, slope f x ^ 2 ∂μH[2]) = ∫ x, ‖L x‖ ^ 2 ∂μH[2] := by
  apply integral_congr_ae
  filter_upwards [charts] with x h
  obtain ⟨⟨a⟩,d⟩ := h
  rw [a.slope_eq d]

#print axioms Radial.slope_eq
#print axioms energy_eq
end
end Klein.Hexagonal
