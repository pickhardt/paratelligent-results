import SixteenRayleigh

/-! # Centering the weighted Rayleigh quotient

The excess second moment at an arbitrary center is a square divided
by the total weight. This also identifies the minimizing constant.
-/
namespace Bolza.Tube
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem total_weight_pos : 0 < ∫ x in (0:ℝ)..1, weight x := by
  have e := m0.1
  simp only [moment, pow_zero, one_mul] at e
  linarith only [e]

theorem second_at_center {u : ℝ → ℝ} (h : Continuous u) (a : ℝ) :
    (∫ x in (0:ℝ)..1, (u x - a)^2 * weight x) =
      variance u + ((∫ x in (0:ℝ)..1, u x * weight x) -
        a * (∫ x in (0:ℝ)..1, weight x))^2 / (∫ x in (0:ℝ)..1, weight x) := by
  have e (x : ℝ) : (u x - a)^2 * weight x =
      u x ^ 2 * weight x - (2*a) * (u x * weight x) + a^2 * weight x := by ring
  have i : IntervalIntegrable (fun x => u x^2 * weight x) volume 0 1 :=
    ((h.pow 2).mul weight_cont).intervalIntegrable _ _
  have j : IntervalIntegrable (fun x => (2*a) * (u x * weight x)) volume 0 1 :=
    (continuous_const.mul (h.mul weight_cont)).intervalIntegrable _ _
  have k : IntervalIntegrable (fun x => a^2 * weight x) volume 0 1 :=
    (continuous_const.mul weight_cont).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_add (i.sub j) k, intervalIntegral.integral_sub i j,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, variance]
  have ne := total_weight_pos.ne'
  field_simp
  ring

theorem variance_min {u : ℝ → ℝ} (h : Continuous u) (a : ℝ) :
    variance u ≤ ∫ x in (0:ℝ)..1, (u x - a)^2 * weight x := by
  rw [second_at_center h a]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) total_weight_pos.le)

#print axioms variance_min
end
end Bolza.Tube
