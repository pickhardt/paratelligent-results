import SixteenNeumann
import Mathlib.Analysis.Calculus.DSlope

/-! # The Picone quotient at a simple zero

Express one factor of the numerator and the denominator using their
continuous divided differences. The remaining factor vanishes at
the node, giving the same value as Lean's totalized quotient. -/
namespace Bolza.Tube

theorem quotient_cont {u y : ℝ → ℝ} {c a b : ℝ} (hu : HasDerivAt u a c)
    (hy : HasDerivAt y b c) (hb : b ≠ 0) (hz : y c = 0) :
    ContinuousAt (fun x => (u x - u c)^2 / y x) c := by
  have du := continuousAt_dslope_same.mpr hu.differentiableAt
  have dy := continuousAt_dslope_same.mpr hy.differentiableAt
  have ne : dslope y c c ≠ 0 := by rw [dslope_same, hy.deriv]; exact hb
  apply ((hu.continuousAt.sub (show ContinuousAt (fun _ : ℝ => u c) c from continuousAt_const)).mul (du.div dy ne)).congr
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases e : x = c
  · simp [e]
  · dsimp only [Pi.div_apply]
    rw [dslope_of_ne u e, dslope_of_ne y e, slope_def_field, slope_def_field, hz, sub_zero,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr e), ← mul_div_assoc, sq]

#print axioms quotient_cont
end Bolza.Tube
