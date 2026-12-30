import TrialEnergy
import Mathlib.Analysis.Complex.Basic

/-! # The pointwise energy with a first-order correction

Write the undeformed gradient as a complex number a, the correcting gradient
as t b and the Beltrami coefficient as t m. The trace-free variation is
V(m,a,b) = -2 Re(conj(m) a b). -/
namespace Bolza.Correct
noncomputable section
open scoped ComplexConjugate
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

def V (m a b : ℂ) : ℝ := -2 * (conj m * a * b).re

theorem V_abs (m a b : ℂ) : |V m a b| ≤ 2 * ‖m‖ * ‖a‖ * ‖b‖ := by
  have h := Complex.abs_re_le_norm (conj m * a * b)
  rw [norm_mul, norm_mul, Complex.norm_conj] at h
  unfold V
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [h]

theorem V_sum (m n a b : ℂ) : V m a b + V n a b = V (m+n) a b := by
  simp only [V,map_add,add_mul,Complex.add_re,mul_add]

theorem V_expand (m a b : ℂ) (t : ℝ) :
    V m (a+t*b) (a+t*b) = V m a a + 2*t*V m a b + t^2 * V m b b := by
  have e : conj m * (a+t*b) * (a+t*b) =
      conj m*a*a + (↑(2*t):ℂ)*(conj m*a*b) + (↑(t^2):ℂ)*(conj m*b*b) := by
    push_cast
    ring
  simp only [V,e,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem norm_expand (a b : ℂ) (t : ℝ) :
    ‖a+t*b‖^2 = ‖a‖^2 + 2*t*(a*conj b).re + t^2*‖b‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    map_mul,Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul]
  ring

def energy (t : ℝ) (m f : ℂ) :=
  ((1+t^2*‖m‖^2)*‖f‖^2+t*V m f f)/(1-t^2*‖m‖^2)

private theorem tail (t e N U : ℝ) (ht : 0 ≤ t) (hu : t ≤ 0.04)
    (he : 0 ≤ e) (hd : e ≤ 0.287) (hn : 0 ≤ N) (hv : U ≤ 1.07*N) :
    ((1+t^2*e)*N+t*U)/(1-t^2*e) ≤
      N+t*U+t^2*e*(2*N+t*U)+0.6*e*t^4*N := by
  have den : 0 < 1-t^2*e := by
    linarith only [mul_le_mul (pow_le_pow_left₀ ht hu 2) hd he (by norm_num)]
  have tail0 : e*(2*N+t*U) ≤ 0.6*N*(1-t^2*e) := by
    have k : 2*N+t*U ≤ 2.0428*N := by
      linarith only [mul_le_mul_of_nonneg_left hv ht,mul_le_mul_of_nonneg_right hu hn]
    linarith only [hn,mul_le_mul_of_nonneg_left k he, mul_le_mul_of_nonneg_right hd hn,
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ ht hu 2) hd he (by norm_num)) hn]
  apply (div_le_iff₀ den).mpr
  linarith only [mul_le_mul_of_nonneg_left tail0 (show 0 ≤ t^4*e by positivity)]

theorem single (a b m : ℂ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 0.04) (hm : ‖m‖ ≤ 0.535) :
    energy t m (a+t*b) ≤
      ‖a‖^2 + 2*t*(a*conj b).re + t^2*‖b‖^2 +
      t * V m a a + 2*t^2*V m a b + t^3*V m b b +
      2*t^2*‖m‖^2*‖a‖^2 + t^3*‖m‖^2*(4*(a*conj b).re + V m a a) +
      t^4*‖m‖^2*(2.4*‖a‖^2+3.2*‖b‖^2) := by
  have hd : ‖m‖^2 ≤ 0.287 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hm 2]
  have diag (f : ℂ) : V m f f ≤ 1.07*‖f‖^2 := by
    linarith only [(le_abs_self _).trans (V_abs m f f),mul_le_mul_of_nonneg_right hm (sq_nonneg ‖f‖)]
  have mix : 2*V m a b ≤ 1.07*(‖a‖^2+‖b‖^2) := by
    linarith only [(le_abs_self _).trans (V_abs m a b),
      mul_le_mul_of_nonneg_right hm (mul_nonneg (norm_nonneg a) (norm_nonneg b)),sq_nonneg (‖a‖-‖b‖)]
  have norm : ‖a+t*b‖^2 ≤ 2*‖a‖^2+0.0032*‖b‖^2 := by
    have top := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a ((t:ℂ)*b)) 2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at top
    linarith only [top,sq_nonneg (‖a‖-t*‖b‖),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) (sq_nonneg ‖b‖)]
  have d : 2*V m a b + t*V m b b + 0.6*‖a+t*b‖^2 ≤ 2.4*‖a‖^2+1.2*‖b‖^2 := by
    linarith only [mix,mul_le_mul_of_nonneg_left (diag b) ht,
      mul_le_mul_of_nonneg_right hu (sq_nonneg ‖b‖),norm,sq_nonneg ‖b‖,sq_nonneg ‖a‖]
  have u := tail t _ _ _ ht hu (sq_nonneg _) hd (sq_nonneg _) (diag (a+t*b))
  change energy t m (a+t*b) ≤ _ at u
  rw [norm_expand, V_expand] at u
  rw [norm_expand] at d
  linarith only [u,mul_le_mul_of_nonneg_left d (show 0 ≤ t^4*‖m‖^2 by positivity)]

end
end Bolza.Correct

