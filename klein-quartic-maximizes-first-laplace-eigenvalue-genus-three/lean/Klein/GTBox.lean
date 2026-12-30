import GTBalance
namespace Klein.Torus
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

theorem bottom : 3.6312 ≤ cosh 1.9632 := by
  have h : 7.122 ≤ exp 1.9632 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [Real.cosh_eq,exp_neg,← one_div]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [h, sq_nonneg (exp 1.9632 - 7.122)]

theorem ceiling : cosh 2.115 ≤ 4.206 := by
  have a : exp (2.115/4) ≤ 1.69682 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 9 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp 2.115 ≤ 8.290 := by
    rw [show exp 2.115 = exp (2.115/4)^4 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
    exact (pow_le_pow_left₀ (exp_pos _).le a 4).trans (by norm_num)
  have h := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2.115)
  rw [Real.cosh_eq,exp_neg,← one_div]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [b,h,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h)]

theorem tiny : cosh 0.1518 ≤ 1.012 := by
  have b : exp 0.1518 ≤ 1.164 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 7 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 0.1518)
  rw [Real.cosh_eq,exp_neg,← one_div]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [b,h,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h)]

theorem rangeC {x : ℝ} (hx : x ∈ box) : 3.6312 ≤ cosh x ∧ cosh x ≤ 4.206 := by
  obtain ⟨h,k⟩ := hx
  have h₀ : 0 ≤ x := by linarith
  exact ⟨bottom.trans (cosh_le_cosh.mpr (by rw [abs_of_nonneg h₀,abs_of_pos (by norm_num : (0:ℝ)<1.9632)]; exact h)),
    (cosh_le_cosh.mpr (by rw [abs_of_nonneg h₀,abs_of_pos (by norm_num : (0:ℝ)<2.115)]; exact k)).trans ceiling⟩

theorem rangeA {a b : ℝ} (ha : a ∈ box) (hb : b ∈ box) :
    25.37 ≤ cosh (a+b) ∧ cosh (a+b) ≤ 35 := by
  obtain ⟨p,q⟩ := rangeC (mid ha hb)
  rw [show cosh (a+b) = 2*cosh ((a+b)/2)^2 - 1 by
    conv => lhs; rw [show a+b = 2*((a+b)/2) by ring,cosh_two_mul,sinh_sq]
    ring]
  constructor <;> linarith only [pow_le_pow_left₀ (by norm_num) p 2,pow_le_pow_left₀ (cosh_pos _).le q 2]

theorem rangeB {a b : ℝ} (ha : a ∈ box) (hb : b ∈ box) :
    1 ≤ cosh (a-b) ∧ cosh (a-b) ≤ 1.012 := by
  obtain ⟨p,q⟩ := ha
  obtain ⟨r,s⟩ := hb
  refine ⟨one_le_cosh _, (cosh_le_cosh.mpr ?_).trans tiny⟩
  rw [abs_of_pos (by norm_num : (0:ℝ)<0.1518),abs_le]
  constructor <;> linarith
#print axioms rangeA
end
end Klein.Torus
