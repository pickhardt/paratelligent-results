import GeoTypes

/-! The Beltrami coframe sends the proposed complex structure to
multiplication by i. Its determinant measures the oriented area of the
pair of tangent vectors v and Jv. -/
namespace Bolza.Geo
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

def J (b v : ℂ) : ℂ :=
  I * (((1 + ‖b‖^2 : ℝ) : ℂ)*v + 2*b*conj v) / ((1 - ‖b‖^2 : ℝ) : ℂ)

theorem J_add (b v w : ℂ) : J b (v+w) = J b v + J b w := by
  simp only [J, map_add]
  ring

theorem J_smul (b : ℂ) (r : ℝ) (v : ℂ) : J b (r • v) = r • J b v := by
  simp only [J, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem det_pos (b : ℂ) (hb : ‖b‖ < 1) : 0 < 1 - ‖b‖^2 := by
  nlinarith [norm_nonneg b]

private theorem norm_identity (b : ℂ) : b * conj b = (‖b‖ : ℂ)^2 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]

theorem J_C (b : ℂ) (hb : ‖b‖ < 1) (v : ℂ) :
    J b v + b * conj (J b v) = I * (v + b * conj v) := by
  have ne := Complex.ofReal_ne_zero.mpr (det_pos b hb).ne'
  simp only [J, map_div₀, map_mul, map_add, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_conj, map_ofNat]
  rw [← mul_div_assoc, ← add_div, div_eq_iff ne]
  push_cast
  linear_combination -2 * I * v * norm_identity b

private theorem recover (b v : ℂ) :
    (v + b * conj v) - b * conj (v + b * conj v) = ((1 - ‖b‖^2 : ℝ) : ℂ) * v := by
  simp only [map_add, map_mul, Complex.conj_conj]
  push_cast
  linear_combination -v * norm_identity b

private theorem coframe_injective (b : ℂ) (hb : ‖b‖ < 1) :
    Function.Injective (fun v : ℂ => v + b * conj v) := by
  intro v w h
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (det_pos b hb).ne')
  change v + b * conj v = w + b * conj w at h
  rw [← recover, ← recover, h]

theorem J_square (b : ℂ) (hb : ‖b‖ < 1) (v : ℂ) : J b (J b v) = -v := by
  apply coframe_injective b hb
  simp only [J_C b hb, map_neg, ← mul_assoc, Complex.I_mul_I]
  ring

theorem coframe_area (b v w : ℂ) :
    (conj (v + b * conj v) * (w + b * conj w)).im =
      (1 - ‖b‖^2) * (conj v * w).im := by
  have e : conj (v + b * conj v) * (w + b * conj w) =
      conj v * w + (conj b * v * w) + conj (conj b * v * w) +
      ((‖b‖^2 : ℝ) : ℂ) * conj (conj v * w) := by
    simp only [map_add, map_mul, Complex.conj_conj, Complex.ofReal_pow]
    linear_combination v * conj w * norm_identity b
  rw [e, Complex.add_im, Complex.add_im, Complex.add_im, Complex.mul_im ((‖b‖^2 : ℝ) : ℂ),
    Complex.ofReal_im, Complex.ofReal_re, Complex.conj_im, Complex.conj_im]
  ring

theorem J_positive (b : ℂ) (hb : ‖b‖ < 1) (v : ℂ) (hv : v ≠ 0) :
    (conj v * J b v).im > 0 := by
  have nz : v + b * conj v ≠ 0 := by
    intro e
    apply hv
    apply coframe_injective b hb
    simpa using e
  have h := coframe_area b v (J b v)
  rw [J_C b hb, mul_left_comm, mul_comm (conj _), Complex.mul_conj,
    Complex.I_mul_im, Complex.ofReal_re, ← Complex.sq_norm] at h
  exact pos_of_mul_pos_right (h ▸ pow_pos (norm_pos_iff.mpr nz) 2) (det_pos b hb).le

#print axioms J_C
#print axioms J_square
#print axioms J_positive
end
end Bolza.Geo
