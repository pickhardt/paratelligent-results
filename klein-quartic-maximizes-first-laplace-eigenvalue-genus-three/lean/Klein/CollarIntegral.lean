import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Klein.Collar
open Real
set_option maxHeartbeats 2000000

private noncomputable def primitive (k x : ℝ) :=
  ((1 + k^2) * sinh x + (sinh x * cos (k*x) + k*cosh x * sin (k*x))) /
    (2 * (1 + k^2))

private theorem primitiveDeriv (x : ℝ) : HasDerivAt (primitive (π / 0.9))
    (cos (π * x / 1.8) ^ 2 * cosh x) x := by
  let k := π / 0.9
  have lin : HasDerivAt (fun t : ℝ => k*t) k x := by
    simpa using (hasDerivAt_id' x).const_mul k
  have h := ((((hasDerivAt_sinh x).const_mul (1+k^2)).add
    (((hasDerivAt_sinh x).mul lin.cos).add
      (((hasDerivAt_cosh x).const_mul k).mul lin.sin))).div_const (2 * (1 + k^2)))
  convert h using 1
  have e : k * x = 2 * (π * x / 1.8) := by unfold k; ring
  rw [e, cos_two_mul]
  field_simp
  ring

/-- Exact weighted mass on the positive half of the collar. -/
theorem evalIntegral : (∫ x in (0:ℝ)..0.9, cos (π * x / 1.8) ^ 2 * cosh x) =
    (sinh 0.9 / 2) * (π^2 / (π^2 + 0.81)) := by
  have c : Continuous (fun x : ℝ => cos (π * x / 1.8) ^ 2 * cosh x) :=
    ((continuous_cos.comp ((continuous_const.mul continuous_id').div_const _)).pow _).mul continuous_cosh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitiveDeriv t) (c.intervalIntegrable _ _)]
  unfold primitive
  rw [div_mul_cancel₀ π (by norm_num : (0.9:ℝ) ≠ 0),cos_pi,sin_pi]
  simp only [mul_zero,sinh_zero,cos_zero,sin_zero,zero_mul,zero_add,add_zero,
    zero_div,sub_zero]
  field_simp
  ring

#print axioms evalIntegral
end Klein.Collar
