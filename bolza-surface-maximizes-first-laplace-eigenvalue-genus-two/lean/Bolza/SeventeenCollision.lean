import SixteenWeighted
import GeoDiskRadius

/-! # Existence of distinct lifts from the area normalization

An injective disk of squared radius b has probability area b/(1-b).
Consequently b cannot exceed one half. In particular each centered
chart identifies two distinct points inside the unit disk. -/
namespace Bolza.Tube
open MeasureTheory Set Bolza.Disk
noncomputable section
set_option maxHeartbeats 1800000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν]

theorem inj_radius_cap {p : ℂ → X} (a : Chart ν p) {b : ℝ} (hb : 0 ≤ b)
    (hlt : b < 1) (hi : InjOn p (patch b)) : b ≤ 1/2 := by
  have nz (t : ℝ) (h : t ∈ uIcc 0 b) : 1-t ≠ 0 := by
    rw [uIcc_of_le hb] at h
    exact (sub_pos.mpr (h.2.trans_lt hlt)).ne'
  have d (t : ℝ) (h : t ∈ uIcc 0 b) :
      HasDerivAt (fun y => (1-y)⁻¹) (((1-t)⁻¹)^2) t := by
    convert ((hasDerivAt_id' t).const_sub 1).inv (nz t h) using 1
    simp [inv_pow]
  have f : ContinuousOn (fun t => 1-t) (uIcc 0 b) := by fun_prop
  have hm : (∫ t in (0:ℝ)..b, 1/(1-t)^2) = (1-b)⁻¹ - 1 := by
    simp only [one_div, ← inv_pow]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((f.inv₀ nz).pow 2).intervalIntegrable]
    simp
  obtain ⟨i,e⟩ := a.radial hb hlt hi (fun _ => 1) continuous_const
  have h := integral_mono i (integrable_const (1:ℝ)) (by
    intro x
    rw [extend_one]
    by_cases hx : x ∈ p '' patch b <;> simp [hx])
  rw [e, hm, integral_const, measureReal_univ_eq_one, one_smul] at h
  have h' : 1 / (1-b) ≤ 2 := by rw [one_div]; linarith only [h]
  linarith only [(div_le_iff₀ (sub_pos.mpr hlt)).mp h']

theorem has_collision {p : X → ℂ → X} (a : ∀ x, Bolza.Disk.Chart ν (p x)) :
    (Bolza.PeriodDisk.displacements p).Nonempty := by
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (show ν univ ≠ 0 by simp)
  have lt : (0.75:ℝ) < 1 := by norm_num
  by_contra h
  have hi : InjOn (p x) (patch 0.75) := by
    intro z hz w hw eq
    by_contra ne
    exact h ⟨_,x,z,w,patch_small lt hz,patch_small lt hw,ne,eq,rfl⟩
  exact (by norm_num : ¬ (0.75:ℝ) ≤ 1/2) (inj_radius_cap (a x) (by norm_num) lt hi)

#print axioms inj_radius_cap
#print axioms has_collision
end
end Bolza.Tube
