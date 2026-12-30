import NextTraceBase

/-! # Composition of the normalized octagon matrices

Keeping the parameter arbitrary in the determinant identity makes it
available in both real embeddings. For the disk action the positive
parameter is the square of the real off-diagonal scaling factor. -/
namespace Bolza.Quasi.Mirrors.Oct
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

private theorem sq_norm_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]

theorem unimod.mul {t : ℝ} {a b c d : ℂ} (p : unimod t a b) (q : unimod t c d) :
    unimod t (first t a b c d) (second a b c d) := by
  unfold unimod at p q ⊢
  calc
    _ = (‖a‖^2 - t*‖b‖^2) * (‖c‖^2 - t*‖d‖^2) := by
      rw [← Complex.ofReal_inj]
      simp only [Complex.ofReal_sub,Complex.ofReal_mul,sq_norm_cast,first,second,
        star_add,star_mul',star_star,show star (t : ℂ) = t from Complex.conj_ofReal _]
      ring
    _ = 1 := by rw [p,q,one_mul]

private theorem ratio : Triangle.a ^ 2 = root - 1 := Real.sq_sqrt Triangle.b_bounds.1.le

theorem eval_den {a b z : ℂ} (p : unimod (root-1) a b) (hz : ‖z‖ < 1) :
    (Triangle.a:ℂ)*star b*z + star a ≠ 0 := by
  intro e
  have n := congrArg (fun v : ℂ => ‖v‖^2) (eq_neg_of_add_eq_zero_left e)
  simp only [norm_mul,norm_neg,norm_star,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    ratio] at n
  have t : 0 ≤ root - 1 := Triangle.b_bounds.1.le
  have h := mul_le_of_le_one_right (mul_nonneg t (sq_nonneg ‖b‖))
    (pow_le_one₀ (norm_nonneg z) hz.le (n:=2))
  unfold unimod at p
  linarith only [n,h,p]

theorem eval_comp {a b c d z : ℂ} (p : unimod (root-1) a b)
    (q : unimod (root-1) c d) (hz : ‖z‖ < 1) (hw : ‖eval c d z‖ < 1) :
    eval (first (root-1) a b c d) (second a b c d) z = eval a b (eval c d z) := by
  have dn := eval_den q hz
  rw [eval,eval,div_eq_div_iff (eval_den (p.mul q) hz) (eval_den p hw)]
  rw [eval,first,second,← ratio,Complex.ofReal_pow]
  simp only [star_add,star_mul',star_star,star_pow,show star (Triangle.a:ℂ) = Triangle.a from
    Complex.conj_ofReal _]
  simp only [Complex.star_def] at dn ⊢
  field_simp
  ring

#print axioms unimod.mul
#print axioms eval_den
#print axioms eval_comp
end
end Bolza.Quasi.Mirrors.Oct
