import EighteenCorrectionPoint

/-! # Cancellation of the cubic terms by pairing J-related frames -/
namespace Bolza.Correct
noncomputable section
open scoped ComplexConjugate
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

def weight (m n a : ℂ) : ℝ := (‖m‖^2+‖n‖^2)/2*‖a‖^2

def leading (t : ℝ) (m n a b : ℂ) :=
  t*(V m a a+V n a a)/2 + t^2*(V m a b-V n a b)

def paired (t : ℝ) (m n a b : ℂ) :=
  (energy t m (a+t*b)+energy t n (a+t*(-b)))/2

private theorem difference (m n : ℂ) (t : ℝ) (small : ‖m+n‖ ≤ 3.424*t) :
    |‖m‖^2-‖n‖^2| ≤ 3.424*t*(‖m‖+‖n‖) := by
  have k := abs_norm_sub_norm_le m (-n)
  rw [norm_neg,sub_neg_eq_add] at k
  rw [show ‖m‖^2-‖n‖^2 = (‖m‖-‖n‖)*(‖m‖+‖n‖) by ring,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (k.trans small) (by positivity)

private theorem direct (m n a : ℂ) (t : ℝ) (small : ‖m+n‖ ≤ 3.424*t) :
    V m a a + V n a a ≤ 6.848*t*‖a‖^2 := by
  rw [V_sum]
  linarith only [(le_abs_self _).trans (V_abs (m+n) a a),
    mul_le_mul_of_nonneg_right small (sq_nonneg ‖a‖)]

private theorem even (m n a : ℂ) (t : ℝ) (ht : 0 ≤ t) (small : ‖m+n‖ ≤ 3.424*t) :
    ‖m‖^2*V m a a + ‖n‖^2*V n a a ≤ 10.272*t*(‖m‖^2+‖n‖^2)*‖a‖^2 := by
  have u := mul_le_mul (difference m n t small) (V_abs n a a) (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at u
  linarith only [u.1,mul_le_mul_of_nonneg_left (direct m n a t small) (sq_nonneg ‖m‖),
    mul_nonneg ht (sq_nonneg ((‖m‖-‖n‖)*‖a‖))]

private theorem odd (m n a b : ℂ) (t : ℝ) (ht : 0 ≤ t) (small : ‖m+n‖ ≤ 3.424*t) :
    4*(‖m‖^2-‖n‖^2)*(a*conj b).re ≤ 13.696*t*((‖m‖^2+‖n‖^2)*‖a‖^2+‖b‖^2/2) := by
  have k := Complex.abs_re_le_norm (a*conj b)
  rw [norm_mul, Complex.norm_conj] at k
  have u := mul_le_mul (difference m n t small) k (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at u
  linarith only [u.2,mul_nonneg ht (sq_nonneg (‖m‖*‖a‖-‖b‖/2)),
    mul_nonneg ht (sq_nonneg (‖n‖*‖a‖-‖b‖/2))]

theorem pair_bound (m n a b : ℂ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 0.04)
    (hm : ‖m‖ ≤ 0.535) (hn : ‖n‖ ≤ 0.535) (small : ‖m+n‖ ≤ 3.424*t) :
    paired t m n a b ≤
      ‖a‖^2 + t^2*‖b‖^2 + leading t m n a b + 2*t^2*weight m n a +
      t^4*(27*weight m n a + 8*‖b‖^2) := by
  have q : V n a (-b) = -V n a b := by simp [V]; ring
  have r : V n (-b) (-b) = V n b b := by simp [V]
  have u := single a (-b) n t ht hu hn
  rw [q,r,map_neg,mul_neg a (conj b),Complex.neg_re,norm_neg] at u
  have v : ‖m‖^2+‖n‖^2 ≤ 0.574 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hm 2,pow_le_pow_left₀ (norm_nonneg _) hn 2]
  have pos := pow_nonneg ht 3
  have pos4 := pow_nonneg ht 4
  unfold paired leading weight
  linarith only [u,single a b m t ht hu hm,
    mul_le_mul_of_nonneg_left (direct m n b t small) pos,
    mul_le_mul_of_nonneg_left (even m n a t ht small) pos,
    mul_le_mul_of_nonneg_left (odd m n a b t ht small) pos,
    mul_le_mul_of_nonneg_right v (mul_nonneg pos4 (sq_nonneg ‖b‖)),
    mul_nonneg pos4 (sq_nonneg ‖b‖),
    mul_nonneg pos4 (mul_nonneg (add_nonneg (sq_nonneg ‖m‖) (sq_nonneg ‖n‖)) (sq_nonneg ‖a‖))]

#print axioms pair_bound
end
end Bolza.Correct
