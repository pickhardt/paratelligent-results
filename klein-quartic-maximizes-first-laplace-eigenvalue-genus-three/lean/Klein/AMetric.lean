import ATrace
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! The hyperbolic distance between a point of the imaginary axis and a point
of its translate controls the diagonal product of any lifting matrix. -/
namespace Klein.Core.Cylinder
open Real Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

private theorem norm_formula (a b : ℝ) {w : ℍ} (hw : w.re = 0) :
    Complex.normSq ((a : ℂ) * (w : ℂ) + b) = (a*w.im)^2 + b^2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, coe_re, coe_im, hw]
  ring

theorem axis_cosh (g : SL(2,ℝ)) {z w : ℍ} (hz : z.re = 0) (hw : w.re = 0) :
    cosh (dist z (g • w)) =
    (((g 0 0 * w.im)^2 + (g 0 1)^2) + z.im^2 * ((g 1 0 * w.im)^2 + (g 1 1)^2)) /
      (2 * z.im * w.im) := by
  let G := SpecialLinearGroup.toGLPos g
  have p : (G • w).im = w.im / Complex.normSq (denom G w) := by
    rw [im_smul_eq_div_normSq]
    change (g.val.det * w.im) / _ = _
    rw [g.property, one_mul]
  have n : (G • w).re^2 + (G • w).im^2 =
      Complex.normSq (num G w) / Complex.normSq (denom G w) := by
    rw [← Complex.normSq_div, ← coe_smul, Complex.normSq_apply, coe_re, coe_im, sq, sq]
  change cosh (dist z (G • w)) = _
  rw [cosh_dist', hz, zero_sub, neg_sq,
    show (G • w).re^2 + z.im^2 + (G • w).im^2 =
      (G • w).re^2 + (G • w).im^2 + z.im^2 by ring, n, p]
  have v : Complex.normSq (num G w) = (g 0 0 * w.im)^2 + (g 0 1)^2 :=
    norm_formula (g 0 0) (g 0 1) hw
  have q : Complex.normSq (denom G w) = (g 1 0 * w.im)^2 + (g 1 1)^2 :=
    norm_formula (g 1 0) (g 1 1) hw
  rw [← v, ← q]
  field_simp [normSq_denom_ne_zero, z.im_ne_zero, w.im_ne_zero]

private theorem square_bound (a b : ℝ) : 2*|a*b| ≤ a^2+b^2 := by
  rw [abs_mul]
  have k := sq_nonneg (|a|-|b|)
  nlinarith only [k, sq_abs a, sq_abs b]

theorem axis_estimate (g : SL(2,ℝ)) {z w : ℍ} (hz : z.re = 0) (hw : w.re = 0) :
    2 * |g 0 0 * g 1 1| - 1 ≤ cosh (dist z (g • w)) := by
  have e : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have p : |g 0 0 * g 1 1| ≤ |g 0 1 * g 1 0| + 1 := by
    rw [show g 0 0 * g 1 1 = g 0 1 * g 1 0 + 1 by linarith only [e]]
    simpa using abs_add_le (g 0 1 * g 1 0) 1
  have u := square_bound (g 0 0 * w.im) (z.im * g 1 1)
  have v := square_bound (g 0 1) (z.im * (g 1 0 * w.im))
  rw [show g 0 0 * w.im * (z.im * g 1 1) = g 0 0 * g 1 1 * (z.im*w.im) by ring,
    abs_mul, abs_of_pos (mul_pos z.im_pos w.im_pos)] at u
  rw [show g 0 1 * (z.im * (g 1 0 * w.im)) = g 0 1 * g 1 0 * (z.im*w.im) by ring,
    abs_mul, abs_of_pos (mul_pos z.im_pos w.im_pos)] at v
  rw [axis_cosh g hz hw, le_div_iff₀ (mul_pos (mul_pos (by norm_num) z.im_pos) w.im_pos)]
  linarith only [u, v, mul_le_mul_of_nonneg_right p (mul_pos z.im_pos w.im_pos).le]

theorem separate {L : ℝ} {x : Box.Point} (ref : Box.Reference L x)
    (g : SL(2,ℝ)) (h : ∀ n : ℤ, 2 * cosh (3.92932 / 2) ≤
      |g 0 0 * exp ((n:ℝ)*L/2) + g 1 1 * exp (-(n:ℝ)*L/2)|)
    {z w : ℍ} (hz : z.re = 0) (hw : w.re = 0) :
    2 * 1.48 < dist z (g • w) := by
  have p : cosh (2 * 1.48) < cosh (dist z (g • w)) := by
    rw [cosh_two_mul]
    linarith only [diagonal ref h, axis_estimate g hz hw, cosh_sq_sub_sinh_sq 1.48]
  rw [cosh_lt_cosh, abs_of_nonneg dist_nonneg] at p
  exact (le_abs_self _).trans_lt p

#print axioms separate
end
end Klein.Core.Cylinder
