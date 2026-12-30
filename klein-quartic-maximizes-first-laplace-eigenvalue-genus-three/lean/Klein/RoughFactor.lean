import BoxState

/-! Lower bounds for the actual state factors and a two-term twist estimate.
Choosing the nonnegative inverse of cosh by continuity lets us use the
existing seam estimate for the coordinate formula directly. -/
namespace Klein.Box
open Real Finset
set_option maxHeartbeats 2500000

private theorem seam_length {r : ℝ} (h : 1 ≤ r) :
    ∃ s : ℝ, 0 ≤ s ∧ cosh s = r := by
  have lo : cosh 0 ≤ r := by rwa [cosh_zero]
  have hi : r ≤ cosh (2*r) := by
    rw [cosh_eq]
    linarith only [add_one_le_exp (2*r), exp_pos (-(2*r))]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show 0 ≤ 2*r by linarith)
    continuous_cosh.continuousOn (show r ∈ Set.Icc (cosh 0) (cosh (2*r)) from ⟨lo,hi⟩)
  exact ⟨s, hs.1, he⟩

theorem Link.factor_lb (a : Link) {x : Point}
    (h : ∀ i : Fin 12, i.val < 6 → Cuff (x i)) :
    (if a.sign = 1 then 1 else (0.35 : ℝ)) ≤ a.factor x := by
  have hi := h a.i a.hi
  have hj := h a.j a.hj
  have hk := h a.k a.hk
  have pos : 0 < sinh (x a.i) * sinh (x a.j) :=
    mul_pos (sinh_pos_iff.mpr (by linarith [hi.1])) (sinh_pos_iff.mpr (by linarith [hj.1]))
  have lb : 1 ≤ a.cosine x := by
    apply (one_le_div pos).mpr
    have c := one_le_cosh (x a.i - x a.j)
    rw [cosh_sub] at c
    linarith only [c, cosh_pos (x a.k)]
  unfold factor
  split
  next hp =>
    apply Real.le_sqrt_of_sq_le
    linarith only [lb, hp]
  next hn =>
    have hm := (sq_eq_one_iff.mp a.sq).resolve_left hn
    obtain ⟨s, hs, he⟩ := seam_length lb
    have hex : cosh s * (sinh (x a.i) * sinh (x a.j)) =
        cosh (x a.i) * cosh (x a.j) + cosh (x a.k) := by
      rw [he, cosine, div_mul_cancel₀ _ pos.ne']
    have low : 0.35 ≤ sinh (s/2) :=
      SeamData.minimal ⟨x a.i, x a.j, x a.k, s, hi, hj, hk, hs, hex⟩
    have eq := cosh_two_mul (s/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cosh_sq, he] at eq
    apply Real.le_sqrt_of_sq_le
    linarith only [eq, hm, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.35) low 2]

private theorem cosh_upper_2095 : cosh 2.095 ≤ 4.3 := by
  have a : exp (2.095/4) ≤ 1.69 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by decide)) ?_
    norm_num [sum_range_succ, Nat.factorial]
  have b : exp 2.095 ≤ 8.2 := by
    have q : exp 2.095 = exp (2.095/4)^4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [q]
    exact (pow_le_pow_left₀ (exp_pos _).le a 4).trans (by norm_num)
  have c : 3 ≤ exp 2.095 := by linarith only [add_one_le_exp 2.095]
  have d : exp (-2.095) ≤ 0.4 := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    linarith
  rw [cosh_eq]
  linarith only [b, d]

/-- The two sign states agree only on the chosen edge. The second can lose a
factor of 0.35 at each end of this edge. -/
theorem twist_of_terms {s t A B : ℝ} (ha : 1 ≤ A) (hb : 0.1225 ≤ B)
    (e : 1/2 * Real.exp s * A + 1/2 * Real.exp t * B ≤ Real.cosh 2.095) :
    s+t ≤ 5.5 := by
  have bound : exp s + 0.1225 * exp t ≤ 8.6 := by
    linarith only [e.trans cosh_upper_2095,
      mul_le_mul_of_nonneg_left ha (exp_pos s).le,
      mul_le_mul_of_nonneg_left hb (exp_pos t).le]
  have amgm := mul_self_le_mul_self (by positivity) bound
  have low : 152 < exp 5.5 := by
    exact lt_of_lt_of_le (by norm_num [sum_range_succ, Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num) 8)
  apply exp_le_exp.mp
  rw [exp_add]
  linarith only [amgm, sq_nonneg (exp s - 0.1225 * exp t), low]

end Klein.Box
