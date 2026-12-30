import HFMass
/-! # The restriction of a holomorphic differential to one core

Parseval on each parallel suffices. Pairing r and -r controls the
whole periodic series before integrating, so no exchange of an
infinite sum and a signed integral is needed.
-/
namespace Klein.Core
open Finset MeasureTheory Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
def energy (L : ℝ) (X Y : ℝ → ℝ) := ∫ s, (X s)^2 + (Y s)^2 ∂arc L

/-- Density is the flat squared norm integrated once around the
parallel. The coefficient includes the square root of its period. -/
structure Modes (t L : ℝ) (X Y : ℝ → ℝ) where
  coeff : ℤ → ℂ
  density : ℝ → ℝ
  regular : Continuous density
  core : density 0 = energy L X Y
  parseval : ∀ r ∈ Set.Icc (-1.48:ℝ) 1.48, HasSum
    (fun k : ℤ => ‖coeff k‖^2 * exp ((-4*π*k/L) * arctan (sinh r))) (density r)
  area : (∫ r in (-1.48:ℝ)..1.48, modeWeight r * density r) ≤ t^2

namespace Modes
variable {t L : ℝ} {X Y : ℝ → ℝ} (m : Modes t L X Y)

theorem reflection (r : ℝ) (hr : r ∈ Set.Icc (-1.48:ℝ) 1.48) :
    m.density 0 + m.density 0 ≤ m.density r + m.density (-r) := by
  have h : -r ∈ Set.Icc (-1.48:ℝ) 1.48 := by
    constructor <;> linarith only [hr.1,hr.2]
  have a := m.parseval 0 (by constructor <;> norm_num)
  apply hasSum_le _ (a.add a) ((m.parseval r hr).add (m.parseval (-r) h))
  intro k
  simp only [sinh_neg,arctan_neg,mul_neg,sinh_zero,arctan_zero,mul_zero,exp_zero,mul_one]
  let x := (-4*π*k/L) * arctan (sinh r)
  have v : 2 ≤ exp x + exp (-x) := by
    linarith only [add_one_le_exp x,add_one_le_exp (-x)]
  simpa only [mul_add,mul_two] using mul_le_mul_of_nonneg_left v (sq_nonneg ‖m.coeff k‖)

include m in
theorem weighted : modeMass * energy L X Y ≤ t^2 := by
  let h (r : ℝ) := modeWeight r * m.density r
  have hc : Continuous h := modeContinuous.mul m.regular
  have a : IntervalIntegrable h volume (-1.48) 1.48 := hc.intervalIntegrable _ _
  have b : IntervalIntegrable (fun r => h (-r)) volume (-1.48) 1.48 :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  have u : (∫ r in (-1.48:ℝ)..1.48, modeWeight r * (m.density 0 + m.density 0))
      ≤ ∫ r in (-1.48:ℝ)..1.48, h r + h (-r) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (modeContinuous.intervalIntegrable _ _ |>.mul_const _) (a.add b)
    intro r hr
    have e : modeWeight (-r) = modeWeight r := by rw [modeWeight,modeWeight,cosh_neg]
    unfold h
    rw [e,← mul_add]
    exact mul_le_mul_of_nonneg_left (m.reflection r hr) (by unfold modeWeight;positivity)
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add a b,
    intervalIntegral.integral_comp_neg,neg_neg,m.core] at u
  have k : (∫ r in (-1.48:ℝ)..1.48, h r) ≤ t^2 := m.area
  unfold modeMass
  linarith only [u,k]

include m in
theorem bound : energy L X Y ≤ 0.665*t^2 := by
  have p : 0 ≤ energy L X Y := integral_nonneg fun s => add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [m.weighted,mul_le_mul_of_nonneg_right mode_lower p,p]

#print axioms bound
end Modes
end
end Klein.Core
