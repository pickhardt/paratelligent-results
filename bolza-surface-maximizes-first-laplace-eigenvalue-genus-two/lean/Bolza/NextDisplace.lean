import NextTraceBase
import GeoDiskRadius

/-! # Displacement from the trace of a disk transformation

Write the transformed point as N/D. The determinant controls the
difference of squared norms of D and N. In the form D − conjugate(z) N
the real part extracts half the trace times the radial defect.
Bounding its square by the squared norm yields the displacement bound. -/

namespace Bolza.Quasi.Mirrors.Oct
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

private theorem det_form (a c z : ℂ) :
    ‖star c*z+star a‖^2 - ‖a*z+c‖^2 = (‖a‖^2-‖c‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

private theorem real_form (a c z : ℂ) :
    (star c*z+star a-star z*(a*z+c)).re = (1-‖z‖^2)*a.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

private theorem norm_form (z n d : ℂ) :
    ‖d - star z*n‖^2 = (1-‖z‖^2)*(‖d‖^2-‖n‖^2) + ‖z*d-n‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

private theorem clamped {z n d : ℂ} {t : ℝ}
    (det : ‖d‖^2-‖n‖^2 = 1-‖z‖^2) (re : (d-star z*n).re = (1-‖z‖^2)*t)
    (hz : ‖z‖ < 1) (hw : ‖n/d‖ < 1) :
    2*t^2-1 ≤ PeriodDisk.coshDist z (n/d) := by
  have u : 0 < 1-‖z‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))
  have v : 0 < 1-‖n/d‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw (by decide))
  have h : 0 < ‖d‖^2 := by linarith only [u,det,sq_nonneg ‖n‖]
  have hd : d ≠ 0 := by
    intro e
    rw [e,norm_zero] at h
    norm_num at h
  have i : (1-‖n/d‖^2)*‖d‖^2 = 1-‖z‖^2 := by
    rw [sub_mul,one_mul,norm_div,div_pow,div_mul_cancel₀ _ h.ne',det]
  have j : ‖z-n/d‖^2*‖d‖^2 = ‖z*d-n‖^2 := by
    rw [← mul_pow,← norm_mul,sub_mul,div_mul_cancel₀ _ hd]
  have bound := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (d-star z*n)) 2
  rw [sq_abs,re,norm_form,det] at bound
  rw [PeriodDisk.coshDist,← sub_le_iff_le_add',le_div_iff₀ (mul_pos u v)]
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc,mul_assoc,i,mul_assoc (2:ℝ),j]
  linarith only [bound]

theorem displacement {a b z : ℂ} (p : unimod (root-1) a b)
    (hz : ‖z‖ < 1) (hw : ‖eval a b z‖ < 1) :
    2 * a.re^2 - 1 ≤ PeriodDisk.coshDist z (eval a b z) := by
  let c := (Triangle.a:ℂ)*b
  have u : ‖a‖^2-‖c‖^2 = 1 := by
    have sq : Triangle.a^2 = root-1 := Real.sq_sqrt Triangle.b_bounds.1.le
    rw [show c = (Triangle.a:ℂ)*b from rfl,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sq]
    exact p
  have d := det_form a c z
  rw [u,one_mul] at d
  have e : star c = (Triangle.a:ℂ)*star b := by
    unfold c
    rw [star_mul',show star (Triangle.a:ℂ) = Triangle.a from Complex.conj_ofReal _]
  unfold eval at hw ⊢
  rw [← e] at hw ⊢
  exact clamped d (real_form a c z) hz hw

#print axioms displacement
end
end Bolza.Quasi.Mirrors.Oct
