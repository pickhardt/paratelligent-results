import BoxLinear

/-! Initial bounds in marked coordinates, before running the tree.
Two adjacent right hexagons and the four positive terms of a quadrilateral
suffice to bound each real twist. -/
namespace Klein.Box
open Real Finset
noncomputable section
set_option maxHeartbeats 3000000

def Cuff (h : ℝ) := 1.96466 ≤ h ∧ h ≤ 2.095

private theorem ceiling : cosh 2.095 ≤ 4.3 := by
  have a : exp (2.095/4) ≤ 1.69 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by decide)) ?_
    norm_num [sum_range_succ,Nat.factorial]
  have b : exp 2.095 ≤ 8.2 := by
    have q : exp 2.095 = exp (2.095/4)^4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [q]
    exact (pow_le_pow_left₀ (exp_pos _).le a 4).trans (by norm_num)
  have c : 3 ≤ exp 2.095 := by linarith only [add_one_le_exp 2.095]
  have d : exp (-2.095) ≤ 0.4 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]; linarith
  rw [cosh_eq]
  linarith only [b,d]

private theorem upper_cuff {h : ℝ} (p : Cuff h) : cosh h ≤ 4.3 := by
  refine le_trans (cosh_le_cosh.mpr ?_) ceiling
  rw [abs_of_pos (show 0 < h by linarith [p.1]),abs_of_pos (by norm_num : (0:ℝ) < 2.095)]
  exact p.2

private theorem lower_cuff {h : ℝ} (p : Cuff h) : 3.5 ≤ cosh h := by
  have lo : 7 ≤ exp h := by
    apply le_trans _ (exp_le_exp.mpr p.1)
    exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num) 8)
  rw [cosh_eq]
  linarith only [lo,exp_pos (-h)]

structure SeamData where
  i : ℝ
  j : ℝ
  k : ℝ
  s : ℝ
  hi : Cuff i
  hj : Cuff j
  hk : Cuff k
  hs : 0 ≤ s
  hex : cosh s * (sinh i * sinh j) = cosh i * cosh j + cosh k

theorem SeamData.minimal (a : SeamData) : 0.35 ≤ sinh (a.s/2) := by
  have l := one_le_cosh (a.i-a.j)
  rw [cosh_sub] at l
  have u := mul_le_mul (upper_cuff a.hi) (upper_cuff a.hj)
    (cosh_pos a.j).le (by norm_num)
  have si : 0 < sinh a.i := sinh_pos_iff.mpr (by linarith [a.hi.1])
  have sj : 0 < sinh a.j := sinh_pos_iff.mpr (by linarith [a.hj.1])
  have b : 1.245 ≤ cosh a.s := by
    apply le_of_mul_le_mul_right _ (mul_pos si sj)
    rw [a.hex]
    linarith only [l,u,lower_cuff a.hk]
  have q := cosh_two_mul (a.s/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_sq] at q
  have e : 0 ≤ sinh (a.s/2) := sinh_nonneg_iff.mpr (div_nonneg a.hs (by norm_num))
  nlinarith only [b,q,e]

/-- Two factors change to sinh when the sign on the chosen cuff flips.
The remaining two factors are the same in both terms. -/
structure Quad (t : ℝ) where
  first : SeamData
  second : SeamData
  p : ℝ
  q : ℝ
  v : ℝ
  retained : cosh (first.s/2) * cosh (second.s/2) * (cosh p*cosh q) * cosh (t/2+v) +
    sinh (first.s/2) * sinh (second.s/2) * (cosh p*cosh q) * cosh (t/2-v) ≤ cosh 2.095

private theorem product_bound (u v : ℝ) : cosh u ^ 2 ≤ cosh (u+v)*cosh (u-v) := by
  rw [cosh_add,cosh_sub,← sq_sub_sq,mul_pow,mul_pow,cosh_sq,cosh_sq]
  linarith only [sq_nonneg (sinh v)]

theorem Quad.twist {t : ℝ} (a : Quad t) : |t| ≤ 5.5 := by
  let u := t/2
  let c := cosh (u+a.v)
  let d := cosh (u-a.v)
  have h (x y : ℝ) : 1 ≤ cosh x * cosh y :=
    one_le_mul_of_one_le_of_one_le (one_le_cosh _) (one_le_cosh _)
  have f := h a.p a.q
  have g := one_le_mul_of_one_le_of_one_le (h (a.first.s/2) (a.second.s/2)) f
  have j : 0.1225 ≤ sinh (a.first.s/2)*sinh (a.second.s/2) * (cosh a.p*cosh a.q) :=
    le_trans (by norm_num) (mul_le_mul
      (mul_le_mul a.first.minimal a.second.minimal (by norm_num)
        (le_trans (by norm_num) a.first.minimal)) f (by norm_num) (by
          have i := a.first.minimal
          have k := a.second.minimal
          exact mul_nonneg (by linarith) (by linarith)))
  have cp : 0 < c := cosh_pos _
  have dp : 0 < d := cosh_pos _
  have e : c+0.1225*d ≤ 4.3 := by
    have m := a.retained.trans ceiling
    dsimp only [u,c,d] at *
    linarith only [m,mul_le_mul_of_nonneg_right g cp.le,mul_le_mul_of_nonneg_right j dp.le]
  have b : cosh u ^ 2 ≤ c*d := product_bound _ _
  have r : cosh u ≤ 7 := by
    have z := mul_self_le_mul_self (by positivity) e
    nlinarith only [b,z,sq_nonneg (c-0.1225*d)]
  have f7 : 7 ≤ cosh 2.75 := by
    have lo : 14 ≤ exp 2.75 := by
      exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
        (sum_le_exp_of_nonneg (by norm_num) 8)
    rw [cosh_eq]; linarith only [lo,exp_pos (-2.75)]
  have b' := cosh_le_cosh.mp (r.trans f7)
  dsimp only [u] at b'
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 2.75)] at b'
  linarith only [b']

#print axioms Quad.twist
end
end Klein.Box
