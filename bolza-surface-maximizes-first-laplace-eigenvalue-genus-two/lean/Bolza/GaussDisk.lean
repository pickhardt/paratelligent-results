import Mathlib.Tactic.LinearCombination
import GaussTriangle

/-! The exact disk parameters from the octahedral mirror triangle. -/
namespace Bolza.Triangle
noncomputable section
open Set MeasureTheory Real
set_option maxHeartbeats 2000000

def b : ℝ := √2 - 1
def a : ℝ := √b
def P : ℝ := a / (1 + √(1-b))
def D : ℝ := (1-P^2)/(2*b*P)
def Q : ℝ := 1/(D+√(D^2-1))

theorem b_bounds : 0 < b ∧ b < 4/9 := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold b
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem p_bounds : 0 < P ∧ P < 2/5 := by
  have x := b_bounds.1
  have y : 0 < 1-b := by linarith [b_bounds.2]
  have h : √b < 2/3 := by nlinarith [Real.sq_sqrt x.le,b_bounds.2]
  have k : 2/3 < √(1-b) := by
    nlinarith [Real.sqrt_nonneg (1-b),Real.sq_sqrt y.le,b_bounds.2]
  unfold P a
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem d_lower : 1 < D := by
  have hb := b_bounds.1
  have hp := p_bounds.1
  apply (one_lt_div (by positivity : 0 < 2*b*P)).mpr
  nlinarith [mul_lt_mul_of_pos_right b_bounds.2 hp, p_bounds.2]

theorem valid : Admissible P Q := by
  have d : 1 < D+√(D^2-1) := by linarith [d_lower,Real.sqrt_nonneg (D^2-1)]
  exact ⟨p_bounds.1,by linarith [p_bounds.2],one_div_pos.mpr (by linarith),
    (div_lt_one (by linarith)).mpr d⟩

theorem circle : 2*P = a*(1+P^2) := by
  have e : a^2 = b := Real.sq_sqrt b_bounds.1.le
  have f := Real.sq_sqrt (show 0 ≤ 1-b by linarith [b_bounds.2])
  unfold P
  field_simp
  linarith only [congrArg (fun t : ℝ => a*t*(1+√(1-b))) e,congrArg (fun t : ℝ => a*t*(1+√(1-b))) f]

theorem top : slope P Q = b := by
  have e := Real.sq_sqrt (show 0 ≤ D^2-1 by nlinarith [d_lower])
  have d : 0 < D+√(D^2-1) := by linarith [d_lower,Real.sqrt_nonneg (D^2-1)]
  have t : 1 + Q^2 = 2*D*Q := by
    unfold Q
    field_simp
    linarith only [congrArg (fun t : ℝ => t*(D+√(D^2-1))) e]
  have hb := b_bounds.1
  have hp := p_bounds.1
  unfold slope
  apply (div_eq_iff (by positivity)).mpr
  rw [t]
  unfold D
  field_simp
  ring

/-- Circular mirror triangle in Cartesian coordinates, omitting the origin. -/
def T : Set Plane := {z | 0 < z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ b*z.1 ∧
  radiusSq z < 1 ∧ 2*z.1 ≤ a*(1+radiusSq z)}

theorem image : chart P Q '' rect = T := by
  rw [valid.image]
  unfold triangle T
  rw [top]
  ext z
  simp only [mem_setOf_eq]
  have e : (1+P^2)*z.1 ≤ P*(1+radiusSq z) ↔ 2*z.1 ≤ a*(1+radiusSq z) := by
    have eq := congrArg (fun t : ℝ => t*(1+radiusSq z)) circle
    dsimp only at eq
    constructor
    · intro h
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+P^2)
      linear_combination 2*h + eq
    · intro h
      linear_combination (1+P^2)/2*h - eq/2
  rw [e]

theorem integral (G : Plane → ℝ) (hg : ContinuousOn G (chart P Q '' square)) :
    96 * (∫ z in T, G z) =
      ∫ r in Icc (0:ℝ) 1, ∫ v in Icc (0:ℝ) 1,
        (96*r*Q*P*(1-P^2)*(1-(Q*v)^2)/(1+P^2*(Q*v)^2)^2) * G (chart P Q (r,v)) := by
  rw [←image,valid.substitution G hg,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [jac]
  ring

#print axioms integral
end
end Bolza.Triangle
