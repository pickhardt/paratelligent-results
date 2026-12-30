import VJac

/-! The Cayley transform from the unit disk to the upper half-plane. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

def upperPoint (z : ℂ) : ℂ := Complex.I * (1+z)/(1-z)

theorem upper_den_ne {z : ℂ} (h : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

theorem upper_im (z : ℂ) : (upperPoint z).im = (1-‖z‖^2)/‖1-z‖^2 := by
  simp only [upperPoint,Complex.div_im,Complex.I_mul_im,Complex.I_mul_re,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.sq_norm]
  rw [Complex.normSq_apply z]
  ring

theorem upper_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < (upperPoint z).im := by
  rw [upper_im]
  exact div_pos (by nlinarith only [h,norm_nonneg z])
    (pow_pos (norm_pos_iff.mpr (upper_den_ne h)) _)

theorem upper_deriv {z : ℂ} (h : ‖z‖ < 1) :
    HasDerivAt upperPoint (2*Complex.I/(1-z)^2) z := by
  have t := hasDerivAt_id' z
  have d := ((t.const_add 1).const_mul Complex.I).div (t.const_sub 1) (upper_den_ne h)
  convert d using 1
  ring

theorem upper_diff {z : ℂ} (h : ‖z‖ < 1) : DifferentiableAt ℂ upperPoint z :=
  (upper_deriv h).differentiableAt

theorem upper_ne {z : ℂ} (h : ‖z‖ < 1) : _root_.deriv upperPoint z ≠ 0 := by
  rw [(upper_deriv h).deriv]
  exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero _ (upper_den_ne h))

theorem upper_injective {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (e : upperPoint z = upperPoint w) : z = w := by
  have c := (div_eq_div_iff (upper_den_ne hz) (upper_den_ne hw)).mp e
  rw [mul_assoc,mul_assoc] at c
  have d := mul_left_cancel₀ Complex.I_ne_zero c
  linear_combination d/2

#print axioms upper_pos
#print axioms upper_diff
#print axioms upper_ne
#print axioms upper_injective
end
end Klein.Stability.Tiles.Triangulation
