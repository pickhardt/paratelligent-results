import QuadSpectral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Identity contribution to the genus-three trace formula

The positive spectral variable is rescaled by 4/5. The differential
and the linear factor in the density each contribute 4/5, so the
genus-three prefactor 4 becomes 64/25.
-/
namespace Klein.Quad
open Real MeasureTheory Set
set_option maxHeartbeats 1200000

theorem identity_term (p : Poly) (D : ℤ) :
    2.56 * integral p D =
      4 * ∫ x in Ioi (0:ℝ), x * spectral p D (x^2+1/4) * tanh (π*x) := by
  let f := fun x : ℝ => x * spectral p D (x^2+1/4) * tanh (π*x)
  have h := integral_comp_mul_left_Ioi f 0 (by norm_num : (0:ℝ) < 4/5)
  rw [mul_zero,smul_eq_mul] at h
  have e : (∫ x in Ioi (0:ℝ), f (4/5*x)) = 4/5 * integral p D := by
    rw [integral,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only [f,spectral,scale]
    rw [show 25/16*((4/5*x)^2+1/4-1/4) = x^2 by ring,
      mul_assoc π (4/5) x,neg_div,exp_neg]
    ring
  rw [e] at h
  change 2.56 * integral p D = 4 * ∫ x in Ioi (0:ℝ), f x
  linarith only [h]

#print axioms identity_term
end Klein.Quad
