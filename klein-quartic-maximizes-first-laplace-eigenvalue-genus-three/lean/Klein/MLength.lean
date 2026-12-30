import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The cost of a pant arc as a function of one signed endpoint

Minimizing over the opposite endpoint leaves a lower bound for the
hyperbolic sine of the length. Two rational supporting quadratics in
sinh (|x|/2) suffice for the entire cuff window. -/
namespace Klein.CuffCost
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

private theorem third {c : ℝ} (hc : 1.96466 ≤ c) : 3.63 ≤ cosh c := by
  have e : 7.13 ≤ exp c := by
    refine le_trans ?_ (exp_le_exp.mpr hc)
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [cosh_eq,exp_neg,← one_div]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [e,sq_nonneg (exp c - 7.13)]

private theorem large {x : ℝ} (hx : x ≤ 2.095) : sinh x ≤ 4.002 := by
  have e : exp (2.095/4) ≤ 1.68836 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 7 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp 2.095 ≤ 8.126 := by
    rw [show exp 2.095 = exp (2.095/4)^4 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
    exact (pow_le_pow_left₀ (exp_pos _).le e 4).trans (by norm_num)
  have l : 0.123 ≤ exp (-2.095) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    linarith
  refine (sinh_le_sinh.mpr hx).trans ?_
  rw [sinh_eq]
  linarith only [b,l]

private theorem small {x : ℝ} (hx : x ≤ 2.04) : sinh x ≤ 3.782 := by
  have e : exp (2.04/4) ≤ 1.66531 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 7 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp 2.04 ≤ 7.692 := by
    rw [show exp 2.04 = exp (2.04/4)^4 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
    exact (pow_le_pow_left₀ (exp_pos _).le e 4).trans (by norm_num)
  have l : 0.13 ≤ exp (-2.04) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    linarith
  refine (sinh_le_sinh.mpr hx).trans ?_
  rw [sinh_eq]
  linarith only [b,l]

private theorem shift₁ : sinh 0.556335 ≤ 0.586 ∧ cosh 0.556335 ≤ 1.16 := by
  have e : exp 0.556335 ≤ 1.7444 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 7 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have l : 0.573 ≤ exp (-0.556335) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    linarith
  have a : sinh 0.556335 ≤ 0.586 := by rw [sinh_eq]; linarith
  refine ⟨a, le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [cosh_sq]
  linarith only [pow_le_pow_left₀ (sinh_nonneg_iff.mpr (by norm_num)) a 2]

private theorem shift₂ : sinh 0.5375 ≤ 0.565 ∧ cosh 0.5375 ≤ 1.15 := by
  have e : exp 0.5375 ≤ 1.712 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 7 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have l : 0.584 ≤ exp (-0.5375) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    linarith
  have a : sinh 0.5375 ≤ 0.565 := by rw [sinh_eq]; linarith
  refine ⟨a, le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [cosh_sq]
  linarith only [pow_le_pow_left₀ (sinh_nonneg_iff.mpr (by norm_num)) a 2]

private theorem seam {h b c H r : ℝ} (h₀ : 1.96466 ≤ h) (b₀ : 1.96466 ≤ b)
    (b₁ : b ≤ 2.095) (c₀ : 1.96466 ≤ c) (hh : sinh h ≤ H)
    (hr : 1 ≤ r) (num : (r-1)*(H*4.002) ≤ 4.63) :
    r ≤ (cosh h * cosh b + cosh c) / (sinh h * sinh b) := by
  have a : 0 < sinh h := sinh_pos_iff.mpr (by linarith)
  have d : 0 < sinh b := sinh_pos_iff.mpr (by linarith)
  have e := one_le_cosh (h-b)
  rw [cosh_sub] at e
  have m := mul_le_mul_of_nonneg_left (mul_le_mul hh (large b₁) d.le (a.le.trans hh))
    (sub_nonneg.mpr hr)
  apply (le_div_iff₀ (mul_pos a d)).mpr
  linarith only [m,num,e,third c₀]

/-- Squaring the perpendicular-frame formula leaves one square as slack. -/
private theorem perpendicular {s x y C D : ℝ} (s₀ : 0 ≤ s)
    (eq : cosh s = C * cosh x * cosh y - sinh x * sinh y)
    (bound : D^2 ≤ C^2-1) : D * cosh x ≤ sinh s := by
  have exactGap : sinh s ^ 2 - (C^2-1)*cosh x^2 =
      (C*cosh x*sinh y - sinh x*cosh y)^2 := by
    rw [sinh_sq s,eq]
    linear_combination (C^2*cosh x^2 - sinh x^2) * cosh_sq_sub_sinh_sq y +
      cosh_sq_sub_sinh_sq x
  apply le_of_sq_le_sq _ (sinh_nonneg_iff.mpr s₀)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right bound (sq_nonneg _)).trans
    (sub_nonneg.mp (exactGap.symm ▸ sq_nonneg _))

private theorem support {a P Q D : ℝ}
    (sb : sinh a ≤ P) (cb : cosh a ≤ Q) (pn : 0 ≤ P)
    (quad : ∀ w : ℝ, P * (1 + w^2 / 2) + Q*w ≤ D * (1 + 2*w^2))
    (x : ℝ) : sinh (a + |x|/2) ≤ D * cosh x := by
  let t := |x|/2
  have tn : 0 ≤ sinh t := sinh_nonneg_iff.mpr (by unfold t; positivity)
  have c : cosh x = 1 + 2*sinh t^2 := by
    have ht : 2*t = |x| := by unfold t; ring
    rw [← cosh_abs, ← ht,cosh_two_mul,cosh_sq]
    ring
  have tangent : cosh t ≤ 1 + sinh t^2/2 := by
    nlinarith only [cosh_sq_sub_sinh_sq t, sq_nonneg (cosh t - 1)]
  rw [sinh_add,c]
  exact (add_le_add
    (mul_le_mul sb tangent (cosh_pos _).le pn)
    (mul_le_mul_of_nonneg_right cb tn)).trans (quad _)

/-- A uniform affine lower bound for the length of an arc crossing a pant.
The parameter x is the signed arclength from the first perpendicular foot.
No upper bound on the third cuff or restrictions on y are needed. -/
theorem arc {h b c s x y : ℝ} (h₀ : 1.96466 ≤ h) (h₁ : h ≤ 2.095)
    (b₀ : 1.96466 ≤ b) (b₁ : b ≤ 2.095) (c₀ : 1.96466 ≤ c) (s₀ : 0 ≤ s)
    (eq : cosh s = ((cosh h * cosh b + cosh c) / (sinh h * sinh b)) *
      cosh x * cosh y - sinh x * sinh y) :
    1.0475 + |x| / 2 - h / 4 ≤ s := by
  rcases le_total h 2.04 with w|w
  · have ratio := seam (r:=1.305) h₀ b₀ b₁ c₀ (small w) (by norm_num) (by norm_num)
    have upper := perpendicular (D:=0.838) s₀ eq (by
      linarith only [pow_le_pow_left₀ (by norm_num) ratio 2])
    have lower : sinh (0.556335 + |x|/2) ≤ 0.838 * cosh x := by
      apply support shift₁.1 shift₁.2 (by norm_num)
      intro t
      nlinarith only [sq_nonneg (2.766*t-1.16)]
    linarith only [h₀,sinh_le_sinh.mp (lower.trans upper)]
  · have ratio := seam (r:=1.289) h₀ b₀ b₁ c₀ (large h₁) (by norm_num) (by norm_num)
    have upper := perpendicular (D:=0.813) s₀ eq (by
      linarith only [pow_le_pow_left₀ (by norm_num) ratio 2])
    have lower : sinh (0.5375 + |x|/2) ≤ 0.813 * cosh x := by
      apply support shift₂.1 shift₂.2 (by norm_num)
      intro t
      nlinarith only [sq_nonneg (2.687*t-1.15)]
    linarith only [w,sinh_le_sinh.mp (lower.trans upper)]

#print axioms arc
end
end Klein.CuffCost
