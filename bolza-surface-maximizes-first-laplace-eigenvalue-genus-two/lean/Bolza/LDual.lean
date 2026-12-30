import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith

/-! # An evaluation bound by completing the square

The real parameter U will be the norm in the moving frame. On a
disk the weight is close enough to the inverse area density to
leave a strict margin in the trace estimate.
-/
namespace Bolza.WeakRank
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem dual {k E : ℂ → ℝ} {H : ℂ → ℂ} (ik : Integrable k)
    (iE : Integrable E) (iH : Integrable (fun z => (k z : ℂ) * H z))
    {M U B : ℝ} (hu : 0 ≤ U) (hm : 0.255 * Real.pi ≤ M)
    (mass : (∫ z, k z) = M) (en : (∫ z, E z) ≤ B)
    (lower : 4 * M * U ≤ ‖∫ z, (k z : ℂ) * H z‖)
    (young : ∀ z, 2 * U * ‖(k z : ℂ) * H z‖ ≤ E z + 4.04 * U^2 * k z) :
    U^2 ≤ (1 / (1.005 * Real.pi)) * B := by
  have t := integral_mono (iH.norm.const_mul (2 * U))
    (iE.add (ik.const_mul (4.04 * U^2))) young
  simp only [Pi.add_apply] at t
  rw [integral_const_mul,integral_add iE (ik.const_mul _),integral_const_mul,mass] at t
  have a := mul_le_mul_of_nonneg_left
    (lower.trans (norm_integral_le_integral_norm _)) (show 0 ≤ 2*U by positivity)
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [a,t,en,mul_le_mul_of_nonneg_right hm (sq_nonneg U),
    mul_nonneg Real.pi_pos.le (sq_nonneg U)]

theorem cost {G W v U : ℝ} (hg : 0 ≤ G) (hw : 0 ≤ W)
    (hc : W * G ≤ 4.04) :
    2 * U * (G * (W * v)) ≤ W * v^2 + 4.04 * U^2 * G := by
  have s := mul_nonneg hw (sq_nonneg (v - U*G))
  have h := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg U) hg)
  linarith only [s,h]

#print axioms dual
end
end Bolza.WeakRank
