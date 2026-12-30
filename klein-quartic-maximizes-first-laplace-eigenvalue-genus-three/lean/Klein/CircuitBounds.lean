import ForcingTrace
namespace Klein.Circuit
open Real
set_option maxHeartbeats 2000000

theorem mono {x y : ℝ} (lo : 0 ≤ x) (h : x ≤ y) : cosh x ≤ cosh y := by
  rw [cosh_le_cosh,abs_of_nonneg lo,abs_of_nonneg (lo.trans h)]
  exact h

private theorem lower {x l : ℝ} (h : 1 ≤ l) (b : l ≤ exp x) :
    (l + 1/l)/2 ≤ cosh x := by
  rw [cosh_eq,exp_neg,← one_div]
  have z := exp_pos x
  have p : 0 < l := by linarith
  have a : 0 ≤ (exp x - l)*(l*exp x-1) :=
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le h (h.trans b)))
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [a]

theorem low6 : 1.22 ≤ cosh (3.92932/6) := by
  have a : 1.924 ≤ exp (3.92932/6) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact le_trans (by norm_num) (lower (by norm_num) a)

theorem low12 : 1.05 ≤ cosh (3.92932/12) := by
  have a : 1.38 ≤ exp (3.92932/12) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact le_trans (by norm_num) (lower (by norm_num) a)

theorem lowCut : 1.5 ≤ cosh 1 := by
  have a : 2.7 ≤ exp 1 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact le_trans (by norm_num) (lower (by norm_num) a)

theorem high : cosh (4.19/4) ≤ 1.606 := by
  have a : exp (4.19/8) ≤ 1.689 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 7 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp (4.19/4) ≤ 2.854 := by
    rw [show (4.19:ℝ)/4 = 4.19/8 + 4.19/8 by norm_num,exp_add]
    exact (mul_self_le_mul_self (exp_pos _).le a).trans (by norm_num)
  have c : 2.84 ≤ exp (4.19/4) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have d : (exp (4.19/4))⁻¹ ≤ 0.353 := by
    rw [← one_div,div_le_iff₀ (exp_pos _)]
    linarith
  rw [cosh_eq,exp_neg]; linarith

/-- Squared annular inequalities for the shorter triangular circuit and
the hexagon. The two angular factors have complementary squares. -/
theorem essential {P h k p a b : ℝ} (lo : 0 ≤ P) (hi : P ≤ 3*4.19)
    (pos : 0 ≤ p) (half : 2*p ≤ P) (angle : a^2+b^2=1)
    (hs : 3.92932 ≤ h) (ks : 3.92932 ≤ k)
    (tri : cosh (h/6) ≤ a * cosh (p/6))
    (hex : cosh (k/12) ≤ b * cosh (P/12)) : False := by
  have t := low6.trans ((mono (by norm_num) (by linarith : 3.92932/6 ≤ h/6)).trans tri)
  have u := low12.trans ((mono (by norm_num) (by linarith : 3.92932/12 ≤ k/12)).trans hex)
  have pa : 0 ≤ a := nonneg_of_mul_nonneg_left (by linarith only [t]) (cosh_pos _)
  have pb : 0 ≤ b := nonneg_of_mul_nonneg_left (by linarith only [u]) (cosh_pos _)
  have t' := t.trans (mul_le_mul_of_nonneg_left
    ((mono (by linarith : 0 ≤ p/6) (by linarith : p/6 ≤ 4.19/4)).trans high) pa)
  have u' := u.trans (mul_le_mul_of_nonneg_left
    ((mono (by linarith : 0 ≤ P/12) (by linarith : P/12 ≤ 4.19/4)).trans high) pb)
  nlinarith only [angle,pow_le_pow_left₀ (by norm_num) t' 2,pow_le_pow_left₀ (by norm_num) u' 2]

theorem single {P h : ℝ} (lo : 0 ≤ P) (hi : P ≤ 3*4.19)
    (sep : cosh (3.92932/2)-1/2 ≤ cosh (h/6))
    (ann : cosh (h/6) ≤ cosh (P/6)/2) : False := by
  have f := Forcing.floorTrace.trans_le (mono (by norm_num) (by norm_num : (1.9632:ℝ) ≤ 3.92932/2))
  have a := (mono (by linarith : 0 ≤ P/12) (by linarith : P/12 ≤ 4.19/4)).trans high
  rw [show P/6 = 2*(P/12) by ring,cosh_two_mul,sinh_sq] at ann
  nlinarith only [f,sep,ann,pow_le_pow_left₀ (cosh_pos _).le a 2]

theorem cappedHex {P b : ℝ} (lo : 0 ≤ P) (hi : P ≤ 3*4.19) (long : 12 ≤ b)
    (ann : cosh (b/12)^2 ≤ cosh (P/12)^2 - 3/4) : False := by
  have a := (mono (by linarith : 0 ≤ P/12) (by linarith : P/12 ≤ 4.19/4)).trans high
  have c := lowCut.trans (mono (by norm_num) (by linarith : 1 ≤ b/12))
  nlinarith only [ann,pow_le_pow_left₀ (cosh_pos _).le a 2,pow_le_pow_left₀ (by norm_num) c 2]

#print axioms essential
#print axioms single
#print axioms cappedHex
end Klein.Circuit
