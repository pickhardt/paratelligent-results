import MirrorMathReflect
import RadialMirror
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The two local chart inequalities on the Poincaré disk. Normalization
of tangent vectors here uses the line element 2 |dw| / (1 - |w|²). -/
namespace Bolza.Mirror
open Finset
noncomputable section
set_option maxHeartbeats 1900000

private theorem p_lt : |p| < 1 := by
  have h : 0.36455 ≤ p ∧ p ≤ 0.36458 := Radial.Mirror.parameter_bounds
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem denom_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 + (p:ℂ) * w ≠ 0 := by
  have h : ‖(p:ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg w) p_lt.le).trans_lt hw
  intro e
  have r : (p:ℂ) * w = -1 := by
    calc
      _ = 1 + (p:ℂ) * w - 1 := by ring
      _ = _ := by rw [e, zero_sub]
  rw [r, norm_neg, norm_one] at h
  exact lt_irrefl _ h

private theorem numerator (w : ℂ) :
    ‖(p:ℂ) + w‖^2 = (p + w.re)^2 + w.im^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add, pow_two]

private theorem denominator (w : ℂ) :
    ‖1 + (p:ℂ) * w‖^2 = (1 + p*w.re)^2 + (p*w.im)^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add, zero_mul, add_zero, sub_zero, pow_two]

theorem inside_iff {w : ℂ} (hw : ‖w‖ < 1) :
    Radial.Mirror.inside w.re w.im ↔ ‖mobius w‖^2 ≤ 0.23 := by
  rw [mobius, norm_div, div_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr (denom_ne hw)) 2),
    numerator, denominator]
  rfl

theorem reflected_iff {w : ℂ} (hw : ‖w‖ < 1) :
    Radial.Mirror.inside (-w.re) w.im ↔ ‖mobius (-star w)‖^2 ≤ 0.23 := by
  have u : ‖-star w‖ < 1 := by simpa using hw
  simpa only [Complex.star_def, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im, neg_neg] using inside_iff u

/-- A tangent vector of hyperbolic length at most one. -/
def Tangent (w u : ℂ) : Prop := 2 * ‖u‖ ≤ 1 - ‖w‖^2

theorem Tangent.small {w u : ℂ} (h : Tangent w u) : ‖u‖ ≤ 1 := by
  unfold Tangent at h
  linarith [sq_nonneg ‖w‖]

theorem disk_factor {w : ℂ} (hw : ‖w‖ < 1) :
    1 - ‖mobius w‖^2 = (1 - p^2) * (1 - ‖w‖^2) / ‖1 + (p:ℂ) * w‖^2 := by
  have h : 0 < ‖1 + (p:ℂ) * w‖^2 := pow_pos (norm_pos_iff.mpr (denom_ne hw)) 2
  rw [mobius, norm_div, div_pow, eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne', one_mul]
  rw [numerator,denominator,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem mobius_deriv {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt mobius (((1-p^2:ℝ):ℂ) / (1+(p:ℂ)*w)^2) w := by
  have A : HasDerivAt (fun z : ℂ => (p:ℂ)+z) 1 w := (hasDerivAt_id' w).const_add _
  have B : HasDerivAt (fun z : ℂ => 1+(p:ℂ)*z) (p:ℂ) w := by
    simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (p:ℂ)).const_add (1:ℂ)
  have h : ((1-p^2:ℝ):ℂ) = 1*(1+(p:ℂ)*w) - ((p:ℂ)+w)*p := by
    push_cast
    ring
  rw [h]
  exact A.div B (denom_ne hw)

theorem mobius_metric {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ‖deriv mobius w‖ ∧ ‖deriv mobius w‖ * (1 - ‖w‖^2) = 1 - ‖mobius w‖^2 := by
  obtain ⟨a,b⟩ := abs_lt.mp p_lt
  have h : 0 < 1 - p^2 := by nlinarith [mul_pos (sub_pos.mpr b) (sub_pos.mpr a)]
  rw [(mobius_deriv hw).deriv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
    norm_pow, disk_factor hw]
  exact ⟨div_pos h (pow_pos (norm_pos_iff.mpr (denom_ne hw)) 2), by ring⟩

theorem tangent_iff {w u : ℂ} (hw : ‖w‖ < 1) :
    Tangent w u ↔ Tangent (mobius w) (deriv mobius w * u) := by
  unfold Tangent
  rw [norm_mul, ← (mobius_metric hw).2, mul_left_comm (2:ℝ) ‖deriv mobius w‖]
  exact (mul_le_mul_left (mobius_metric hw).1).symm

theorem tangent_reflect {w u : ℂ} : Tangent (-star w) (-star u) ↔ Tangent w u := by
  simp only [Tangent,norm_neg,norm_star]

#print axioms inside_iff
#print axioms tangent_iff
end
end Bolza.Mirror
