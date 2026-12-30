import PeriodRiseCycles
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The circle about 1/2 enclosing 0 and 1 has a single-valued lift.
On 1/2 < |w| < 1 the two inner roots combine to w²(1−1/(4w²)).
The residual factor and x+1 have positive real part. Each of x±i
has nonzero imaginary part. Hence the principal square root works on
all four factors simultaneously over the whole annulus. -/
namespace Bolza.PC
open Filter Topology
open Complex (I)
noncomputable section
set_option maxHeartbeats 350000
namespace RoundPath

def R (z : ℂ) := Complex.exp (Complex.log z / 2)
def w (z : ℂ) := z-1/2
def inside (z : ℂ) := 1-1/(4*w z ^ 2)
def lift (z : ℂ) := w z * R (inside z) * R (z+1) * R (z-I) * R (z+I)
def annulus (z : ℂ) := 1/2 < ‖w z‖ ∧ ‖w z‖ < 1

theorem R_sq {s : ℂ} (hs : s ∈ Complex.slitPlane) : R s ^ 2 = s := by
  rw [R,sq,← Complex.exp_add,add_halves,Complex.exp_log (Complex.slitPlane_ne_zero hs)]

theorem R_diff {s : ℂ} (hs : s ∈ Complex.slitPlane) : DifferentiableAt ℂ R s :=
  (Complex.differentiableAt_log hs).div_const 2 |>.cexp

theorem w_ne {z : ℂ} (h : annulus z) : w z ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) h.1))

theorem slit {z : ℂ} (h : annulus z) :
    inside z ∈ Complex.slitPlane ∧ z+1 ∈ Complex.slitPlane ∧
    z-I ∈ Complex.slitPlane ∧ z+I ∈ Complex.slitPlane := by
  have a := abs_lt.mp ((Complex.abs_re_le_norm (w z)).trans_lt h.2)
  have b := abs_lt.mp ((Complex.abs_im_le_norm (w z)).trans_lt h.2)
  norm_num [w] at a b
  have c : ‖1/(4*w z ^ 2)‖ < 1 := by
    rw [norm_div,norm_mul,norm_one,Complex.norm_ofNat,norm_pow]
    have hw := h.1
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  refine ⟨Or.inl ?_,Or.inl ?_,Or.inr ?_,Or.inr ?_⟩
  · rw [inside,Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt c)
  · rw [Complex.add_re,Complex.one_re]
    linarith only [a.1]
  · rw [Complex.sub_im,Complex.I_im]
    linarith only [b.2]
  · rw [Complex.add_im,Complex.I_im]
    linarith only [b.1]

theorem equation {z : ℂ} (h : annulus z) : lift z ^ 2 = z^5 - z := by
  have e := slit h
  have p : w z ^ 2 * inside z = z * (z-1) := by
    rw [inside,mul_sub,mul_one,show w z^2 * (1/(4*w z^2)) = 1/4 by
      have := w_ne h
      field_simp; ring]
    unfold w
    ring
  have q : (z-I)*(z+I) = z^2+1 := by
    rw [mul_comm,← sq_sub_sq,Complex.I_sq]
    ring
  rw [lift,mul_pow,mul_pow,mul_pow,mul_pow,R_sq e.1,R_sq e.2.1,R_sq e.2.2.1,
    R_sq e.2.2.2,p,mul_assoc _ (z-I),q]
  ring


end RoundPath
end
end Bolza.PC
