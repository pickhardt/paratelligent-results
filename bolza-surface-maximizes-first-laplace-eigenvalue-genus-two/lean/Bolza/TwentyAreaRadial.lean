import NineteenTiles
import GaussDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Radial integration in the circular triangle chart

For fixed v the squared radius is r² R and the Euclidean Jacobian
is r C. Integrating the resulting rational function removes the
factor 1-R. -/
namespace Bolza.Triangle
noncomputable section
open MeasureTheory Set Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

theorem area_radial (C R : ℝ) (h : R ∈ Ico (0:ℝ) 1) :
    (∫ r in Icc (0:ℝ) 1, r*C * (4/(1-r^2*R)^2)) = 2*C/(1-R) := by
  have pos {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : 0 < 1-r^2*R :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left h.1
      (by nlinarith [hr.1,hr.2] : r^2 ≤ 1)) h.2)
  have d (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => 2*C*r^2/(1-r^2*R)) (r*C * (4/(1-r^2*R)^2)) r := by
    rw [uIcc_of_le zero_le_one] at hr
    have a := (hasDerivAt_id' r).pow 2
    convert (a.const_mul (2*C)).div ((a.mul_const R).const_sub 1) (pos hr).ne' using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have cont : ContinuousOn (fun r => r*C * (4/(1-r^2*R)^2)) (Icc (0:ℝ) 1) :=
    ContinuousOn.mul (by fun_prop)
      (continuousOn_const.div (by fun_prop) (fun _ hr => (pow_pos (pos hr) _).ne'))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (cont.integrableOn_compact isCompact_Icc))]
  simp

theorem area_outer (c : ℝ) :
    (∫ v in Icc (0:ℝ) 1, 2*c/(1+(c*v)^2)) = 2*arctan c := by
  have d (v : ℝ) (_ : v ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => 2*arctan (c*v)) (2*c/(1+(c*v)^2)) v := by
    convert ((hasDerivAt_id' v).const_mul c).arctan.const_mul 2 using 1
    ring
  have cont : Continuous (fun v => 2*c/(1+(c*v)^2)) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (cont.intervalIntegrable _ _)]
  simp

#print axioms area_radial
#print axioms area_outer
end
end Bolza.Triangle
