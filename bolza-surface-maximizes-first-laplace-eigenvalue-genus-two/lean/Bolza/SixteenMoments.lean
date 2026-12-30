import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # Hyperbolic moments on the normal interval

The rescaling t = R x puts all integrals on [0,1]. Combining two
integrations by parts gives a recurrence with no intermediate odd
sinh moments. The exponent in the second boundary term is n+1, so
its contribution at zero vanishes even when n=0.
-/
namespace Bolza.Tube
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

def R : ℝ := 1.565724
def weight (x : ℝ) := Real.cosh (R*x)
def moment (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x^n * weight x

theorem weight_cont : Continuous weight := by
  unfold weight
  fun_prop

theorem weight_pos (x : ℝ) : 0 < weight x := Real.cosh_pos _

theorem moment_zero : R * moment 0 = Real.sinh R := by
  have h (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun y => Real.sinh (R*y)) (R * weight x) x := by
    simpa only [weight, mul_one, one_mul, mul_comm R] using
      ((hasDerivAt_id' x).const_mul R).sinh
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.mul weight_cont).intervalIntegrable _ _)
  simpa only [moment, pow_zero, one_mul, mul_zero, mul_one,
    Real.sinh_zero, sub_zero, intervalIntegral.integral_const_mul] using e

theorem moment_step (n : ℕ) : R^2 * moment (n+2) = R * Real.sinh R -
    (n+2:ℝ)*Real.cosh R + (n+2:ℝ)*(n+1:ℝ)*moment n := by
  have h (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun y => R * y^(n+2) * Real.sinh (R*y) -
          (n+2:ℝ) * y^(n+1) * Real.cosh (R*y))
        (R^2 * (x^(n+2) * weight x) -
          ((n+2:ℝ)*(n+1:ℝ)) * (x^n * weight x)) x := by
    have d := hasDerivAt_id' x
    have z := d.const_mul R
    convert (((d.pow (n+2)).const_mul R).mul z.sinh).sub
      (((d.pow (n+1)).const_mul (n+2:ℝ)).mul z.cosh) using 1
    simp only [weight, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, show n+2-1=n+1 by omega]
    ring
  have m (a : ℝ) (k : ℕ) :
      IntervalIntegrable (fun x => a * (x^k * weight x)) volume 0 1 :=
    (continuous_const.mul ((continuous_id'.pow k).mul weight_cont)).intervalIntegrable _ _
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt h ((m _ _).sub (m _ _))
  rw [intervalIntegral.integral_sub (m _ _) (m _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e
  simp only [one_pow, mul_one, zero_pow (by omega : n+2 ≠ 0),
    zero_pow (by omega : n+1 ≠ 0), mul_zero, zero_mul, sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

#print axioms moment_zero
#print axioms moment_step
end
end Bolza.Tube
