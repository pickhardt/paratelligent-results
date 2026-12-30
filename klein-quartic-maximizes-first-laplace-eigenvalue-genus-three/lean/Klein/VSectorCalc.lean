import UPlace

/-! The circular boundary cuts each ray of the spectral sector once.
The smaller root is written in rationalized form. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Real Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 29000

def cutoff (φ : ℝ) :=
  √(t eta^2-3) / (cos φ + √(cos φ ^ 2 - (t eta^2-3)))

theorem cutoff_cos {φ : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) : 0.895 ≤ cos φ := by
  have e := cos_le_cos_of_nonneg_of_le_pi h.1
    (show t₀ ≤ π by unfold t₀; linarith only [pi_pos]) h.2
  linarith only [e,t_angle,trace_limits.1]

theorem cutoff_disc {φ : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) :
    0 < cos φ ^ 2 - (t eta^2-3) := by
  nlinarith only [cutoff_cos h,trace_limits.1,trace_limits.2]

private theorem denom_lower {φ : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) :
    0.895 ≤ cos φ + √(cos φ ^ 2 - (t eta^2-3)) :=
  (cutoff_cos h).trans (le_add_of_nonneg_right (sqrt_nonneg _))

theorem cutoff_bounds {φ : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) :
    0 < cutoff φ ∧ cutoff φ ≤ 0.753 := by
  have p := lt_of_lt_of_le (show (0:ℝ) < 0.895 by norm_num) (denom_lower h)
  exact ⟨div_pos radial_limits.1 p,(div_le_iff₀ p).mpr
    (by linarith only [denom_lower h,radial_limits.2])⟩

theorem cutoff_cont : ContinuousOn cutoff (Set.Icc (0:ℝ) t₀) := by
  unfold cutoff
  refine continuousOn_const.div (by fun_prop) (fun φ h => ?_)
  linarith only [denom_lower h]

private theorem cutoff_roots {φ : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) :
    cutoff φ * (cos φ + √(cos φ ^ 2 - (t eta^2-3))) = √(t eta^2-3) ∧
    √(t eta^2-3) * cutoff φ = cos φ - √(cos φ ^ 2 - (t eta^2-3)) := by
  have n : cos φ + √(cos φ ^ 2 - (t eta^2-3)) ≠ 0 := by linarith only [denom_lower h]
  unfold cutoff
  refine ⟨div_mul_cancel₀ _ n,?_⟩
  rw [← mul_div_assoc,div_eq_iff n,← sq,sq_sqrt (sub_nonneg.mpr eta_split)]
  linear_combination sq_sqrt (cutoff_disc h).le

theorem cutoff_iff {φ r : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) (hr : 0 ≤ r) (u : r ≤ 0.753) :
    2*(r*cos φ) ≤ √(t eta^2-3)*(1+r^2) ↔ r ≤ cutoff φ := by
  let d := cos φ + √(cos φ ^ 2 - (t eta^2-3)) - √(t eta^2-3)*r
  have dp : 0 < d := by
    unfold d
    linarith only [denom_lower h,mul_le_mul radial_limits.2 u hr (by norm_num : (0:ℝ)≤0.6)]
  have e : 2*(r*cos φ) - √(t eta^2-3)*(1+r^2) = (r-cutoff φ)*d := by
    unfold d
    linear_combination (cutoff_roots h).1 - r * (cutoff_roots h).2
  rw [←sub_nonpos,e,←le_div_iff₀ dp,zero_div,sub_nonpos]

theorem cutoff_identity {φ : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) :
    2 * cutoff φ ^ 2 / (1 - cutoff φ ^ 2) = cos φ / √(cos φ ^ 2 - (t eta^2-3)) - 1 := by
  have d := (sqrt_pos.mpr (cutoff_disc h)).ne'
  have p : 0 < 1 - cutoff φ^2 := by nlinarith only [(cutoff_bounds h).1,(cutoff_bounds h).2]
  rw [div_sub_one d,div_eq_div_iff p.ne' d]
  linear_combination cutoff φ * (cutoff_roots h).1 + (cutoff_roots h).2

#print axioms cutoff_bounds
#print axioms cutoff_cont
#print axioms cutoff_iff
#print axioms cutoff_identity
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
