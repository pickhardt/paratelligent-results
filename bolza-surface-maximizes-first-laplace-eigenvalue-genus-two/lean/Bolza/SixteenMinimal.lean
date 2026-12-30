import SixteenPicone
import SixteenNode
import SixteenQuotient
import SixteenVariance
import SixteenSplit

/-! # The one-node mode minimizes the Neumann Rayleigh quotient

Subtract the test function's value at the node c. Picone's identity
applies on either side. The apparent pole of the boundary term is
removable because the numerator vanishes to second order and the
mode has a simple zero. Weighted centering can only decrease the
second moment, giving the desired inequality for the original test.
-/
namespace Bolza.Tube.Eigenmode
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

theorem minimal {ξ : ℝ} (e : Eigenmode ξ) : NeumannGap ξ := by
  intro u v cu cv hu
  obtain ⟨c,hc,hz,hq,nz⟩ := e.strict_node
  let B := fun x => e.q x * ((u x - u c)^2 / e.y x)
  have hb : ContinuousOn B (Icc 0 1) := by
    intro x hx
    by_cases he : x = c
    · subst x
      have nd := div_ne_zero hq (weight_pos c).ne'
      exact (e.q_cont c hx).mul
        (quotient_cont (hu c) (e.dy c hx) nd hz).continuousWithinAt
    · exact (e.picone hu (u c) x hx (nz x hx he)).choose_spec.1.continuousAt.continuousWithinAt
  have he : B 0 = B 1 := by simp only [B, e.left, e.right, zero_mul]
  have d : Continuous (fun x => v x^2 * weight x) := (cv.pow 2).mul weight_cont
  have f : Continuous (fun x => ξ * R^2 * ((u x - u c)^2 * weight x)) :=
    continuous_const.mul (((cu.sub continuous_const).pow 2).mul weight_cont)
  have b := split_integral hc (d.sub f) hb
    (fun x hx ne => e.picone hu (u c) x hx (nz x hx ne)) he
  rw [intervalIntegral.integral_sub (d.intervalIntegrable 0 1) (f.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at b
  exact le_trans (mul_le_mul_of_nonneg_left (variance_min cu (u c))
    (mul_nonneg e.pos.le (sq_nonneg _))) (sub_nonneg.mp b)

theorem bound {ξ : ℝ} (e : Eigenmode ξ) : ξ < 3.838878 := e.minimal.lt

#print axioms minimal
#print axioms bound
end
end Bolza.Tube.Eigenmode
