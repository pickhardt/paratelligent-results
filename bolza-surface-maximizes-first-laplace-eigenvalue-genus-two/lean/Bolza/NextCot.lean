import NextTraceBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The octagon normalization

The double-angle identities identify the cotangent in the direction
matrices. Dividing their off-diagonal magnitude by this cotangent
then gives exactly the offset of the axial disk translation. -/

namespace Bolza.Quasi.Mirrors.Oct
noncomputable section
set_option maxHeartbeats 1600000

theorem cot_eighth : Real.cos (Real.pi/8) / Real.sin (Real.pi/8) = 1 + root := by
  have s := Real.sin_two_mul (Real.pi/8)
  have c := Real.cos_two_mul (Real.pi/8)
  rw [show 2*(Real.pi/8) = Real.pi/4 by ring,Real.sin_pi_div_four] at s
  rw [show 2*(Real.pi/8) = Real.pi/4 by ring,Real.cos_pi_div_four] at c
  have ps : 0 < Real.sin (Real.pi/8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have pc : 0 < Real.cos (Real.pi/8) :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  rw [div_eq_iff ps.ne',root]
  apply mul_left_cancel₀ pc.ne'
  linarith only [s,c,congrArg (fun t : ℝ => Real.sqrt 2 * t) s,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem factor : Real.sqrt ((1 + root)^2 - 1) = (1 + root)*axialOffset := by
  have ha : Triangle.a^2 = root-1 := Real.sq_sqrt Triangle.b_bounds.1.le
  have hr : root^2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (1+root)^2-1 = ((1+root)*axialOffset)^2 := by
    rw [axialOffset,mul_pow,div_pow,mul_pow,ha,show 1+(root-1) = root by ring,hr]
    linear_combination (-2*root-1)*hr
  have ap : 0 < Triangle.a := Real.sqrt_pos.mpr Triangle.b_bounds.1
  rw [e,Real.sqrt_sq (by unfold axialOffset root; positivity)]

#print axioms cot_eighth
#print axioms factor
end
end Bolza.Quasi.Mirrors.Oct
