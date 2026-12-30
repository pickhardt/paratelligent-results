import SixteenSheets
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Centered disk coordinates from the upper half-plane

The Cayley transform based at w has an arbitrary unit phase η. Its
denominator has positive imaginary part throughout the upper half-plane.
The norm identity and the differential have matching denominators,
which cancel in the hyperbolic length formula.
-/
namespace Bolza.Tube
open Metric
noncomputable section
set_option maxHeartbeats 1600000

def cayley (w η z : ℂ) : ℂ := η * ((z-w) / (z - star w))

theorem cayley_self (w η : ℂ) : cayley w η w = 0 := by simp [cayley]

variable {w η z : ℂ}

theorem cayley_denom (hw : 0 < w.im) (hz : 0 < z.im) : z - star w ≠ 0 := by
  have pos : 0 < (z-star w).im := by
    rw [Complex.sub_im,Complex.star_def,Complex.conj_im,sub_neg_eq_add]
    exact add_pos hz hw
  exact fun eq => (lt_irrefl (0:ℝ)) (by simpa only [eq,Complex.zero_im] using pos)

private theorem cayley_diff (w z : ℂ) :
    ‖z - star w‖^2 - ‖z-w‖^2 = 4 * w.im * z.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem cayley_defect (hw : 0 < w.im) (he : ‖η‖ = 1) (hz : 0 < z.im) :
    1-‖cayley w η z‖^2 = (4 * w.im * z.im) / ‖z - star w‖^2 := by
  have hd := pow_ne_zero 2 (norm_ne_zero_iff.mpr (cayley_denom hw hz))
  rw [cayley,norm_mul,he,one_mul,norm_div,div_pow,← cayley_diff,sub_div,div_self hd]

theorem cayley_ball (hw : 0 < w.im) (he : ‖η‖ = 1) (hz : 0 < z.im) :
    cayley w η z ∈ Metric.ball (0:ℂ) 1 := by
  have pos : 0 < 1-‖cayley w η z‖^2 := by
    rw [cayley_defect hw he hz]
    exact div_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (cayley_denom hw hz)))
  rw [mem_ball,dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow]; exact sub_pos.mp pos)

theorem cayley_smooth (hw : 0 < w.im) (hz : 0 < z.im) :
    ContDiffAt ℝ 1 (cayley w η) z := by
  have h : ContDiffAt ℂ 1 (cayley w η) z :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).div
      (contDiffAt_id.sub contDiffAt_const) (cayley_denom hw hz))
  exact h.restrict_scalars ℝ

theorem cayley_deriv (hw : 0 < w.im) (hz : 0 < z.im) (v : ℂ) :
    fderiv ℝ (cayley w η) z v = v * (η * ((w - star w)/(z - star w)^2)) := by
  have dh := (((hasDerivAt_id' z).sub_const w).div
    ((hasDerivAt_id' z).sub_const (star w)) (cayley_denom hw hz)).const_mul η
  have hc : HasDerivAt (cayley w η) (η * ((w - star w)/(z - star w)^2)) z := by
    rw [show w - star w = 1 * (z - star w) - (z - w) * 1 by ring]
    exact dh
  rw [(hc.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem cayley_metric (hw : 0 < w.im) (he : ‖η‖ = 1) (hz : 0 < z.im) (v : ℂ) :
    4 * ‖fderiv ℝ (cayley w η) z v‖^2 * z.im^2 =
      (1-‖cayley w η z‖^2)^2 * ‖v‖^2 := by
  have h := cayley_diff w w
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  rw [cayley_defect hw he hz,cayley_deriv hw hz,norm_mul,norm_mul,he,one_mul,
    norm_div,norm_pow,mul_pow,div_pow,h,div_pow]
  ring

#print axioms cayley_self
#print axioms cayley_ball
#print axioms cayley_smooth
#print axioms cayley_metric
end
end Bolza.Tube
