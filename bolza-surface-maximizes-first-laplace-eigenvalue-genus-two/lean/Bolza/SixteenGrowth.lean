import SixteenPhase

/-! # Integral comparison in the exponential weight

The exponential primitive gives the contraction factor R/2. Rounding
it up to 0.8 keeps the bound uniform on the whole normal interval.
-/
namespace Bolza.Tube
open Set Real
noncomputable section
set_option maxHeartbeats 1600000

theorem growth {f g : ℝ → ℝ} {L D x : ℝ} (cf : Continuous f) (cg : Continuous g)
    (hl : 0 ≤ L) (hd : 0 ≤ D) (hx : x ∈ Icc (0:ℝ) 1)
    (le : ∀ t ∈ Icc (0:ℝ) 1, |f t - g t| ≤ L + R * (exp (2*t) * D)) :
    |(∫ t in (0:ℝ)..x, f t) - (∫ t in (0:ℝ)..x, g t)| ≤
      exp (2*x) * (L + 0.8*D) := by
  have cont : Continuous (fun t : ℝ => L + R * (exp (2*t) * D)) := by fun_prop
  have deriv (t : ℝ) (_ : t ∈ uIcc 0 x) :
      HasDerivAt (fun y => L*y + (R/2) * (exp (2*y) * D)) (L + R * (exp (2*t) * D)) t := by
    have a := hasDerivAt_id' t
    convert (a.const_mul L).add ((((a.const_mul 2).exp).mul_const D).const_mul (R/2)) using 1
    ring
  rw [← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
  refine (intervalIntegral.integral_mono_on hx.1
    ((cf.sub cg).abs.intervalIntegrable _ _) (cont.intervalIntegrable 0 x)
    (fun t ht => le t ⟨ht.1, ht.2.trans hx.2⟩)).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (cont.intervalIntegrable 0 x)]
  have h : x ≤ exp (2*x) := hx.2.trans (one_le_exp (by linarith only [hx.1]))
  have u := mul_le_mul_of_nonneg_left h hl
  have v := mul_le_mul_of_nonneg_right (by norm_num [R] : R/2 ≤ 0.8)
    (mul_nonneg (exp_pos (2*x)).le hd)
  have w := mul_nonneg (by norm_num [R] : 0 ≤ R/2) hd
  rw [mul_zero, mul_zero, exp_zero]
  linarith only [u,v,w]

#print axioms growth
end
end Bolza.Tube
