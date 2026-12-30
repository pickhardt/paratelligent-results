import Heat
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

namespace Bolza.Thermal
open Set MeasureTheory Real
noncomputable section
set_option maxHeartbeats 5000000

def monomial (a r x : ℝ) := x ^ (a-1) * exp (-(r*x))

theorem moment {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x in Ioi (0:ℝ), monomial a r x = (1 / r)^a * Gamma a :=
  integral_rpow_mul_exp_neg_mul_Ioi ha hr

theorem finite {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (monomial a r) (Ioi (0:ℝ)) := by
  by_contra h
  have t := moment ha hr
  rw [integral_undef h] at t
  exact (ne_of_gt (mul_pos (rpow_pos_of_pos (by positivity) a) (Gamma_pos_of_pos ha))) t.symm

def term (a x : ℝ) := x * (1-0.35*x^2) * exp (-(a*x))

private theorem terms (a : ℝ) : term a = fun x => monomial 2 a x - 0.35*monomial 4 a x := by
  funext x
  unfold term monomial
  rw [show (2:ℝ)-1=↑(1:ℕ) by norm_num,show (4:ℝ)-1=↑(3:ℕ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast]; norm_num; ring

theorem termInt {a : ℝ} (ha : 0 < a) :
    IntegrableOn (term a) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), term a x) = 1/a^2 - 2.1/a^4 := by
  have f := finite (a:=2) (by norm_num) ha
  have g := (finite (a:=4) (by norm_num) ha).const_mul (0.35:ℝ)
  rw [terms]
  refine ⟨f.sub g,?_⟩
  rw [integral_sub f g,integral_const_mul,moment (by norm_num) ha,moment (by norm_num) ha]
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast,
    Real.rpow_natCast, show Gamma ↑(2:ℕ) = 1 by simp,
    show Gamma ↑(4:ℕ) = 6 by simp [Nat.factorial]]
  norm_num [Nat.factorial]; field_simp; ring

end
end Bolza.Thermal
