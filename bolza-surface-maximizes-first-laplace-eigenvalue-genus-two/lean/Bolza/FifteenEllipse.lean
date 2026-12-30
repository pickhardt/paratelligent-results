import FifteenCertificates

/-! # A joint bound on the third and fifth brackets

The two holomorphic terms in the degree-39 certificate share a single
budget. Retaining them together cuts the rectangular localization region
down to an ellipse. The axes below are rounded outwards.
-/
namespace Bolza.Crossing
open Signs
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

/-- Two distinct terms can be kept in a nonnegative dot product. -/
theorem pair_le_hol (c : List ℤ) (H : ℕ → ℝ) (hc : ready c = true)
    (hn : ∀ i, 0 ≤ H i) (i j : ℕ) (lt : i < j) :
    (coeff c i:ℝ) * H i + (coeff c j:ℝ) * H j ≤ hol c H := by
  induction c generalizing H i j with
  | nil => simp [coeff, hol]
  | cons a c ih =>
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at hc
    cases j with
    | zero => omega
    | succ j =>
      rw [hol]
      cases i with
      | zero =>
        simp only [coeff]
        exact add_le_add le_rfl (component c (fun k => H (k+1)) hc.2 (fun k => hn _) j).2
      | succ i =>
        simp only [coeff]
        have head := mul_nonneg (by exact_mod_cast hc.1 : (0:ℝ) ≤ a) (hn 0)
        exact (ih (fun k => H (k+1)) hc.2 (fun k => hn _) i j
          (Nat.lt_of_succ_lt_succ lt)).trans (le_add_of_nonneg_left head)

private theorem joint {A B C u v : ℝ} (pos : 0 ≤ A)
    (hB : A < B) (hC : A < C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : B*u + C*v ≤ A) : u + v < 1 := by
  have m := lt_min hB hC
  apply lt_of_mul_lt_mul_left _ (pos.trans m.le)
  rw [mul_one, mul_add]
  exact lt_of_le_of_lt ((add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left B C) hu)
    (mul_le_mul_of_nonneg_right (min_le_right B C) hv)).trans h) m

variable {H σ Q T : ℕ → ℝ} {d g f : ℝ}

/-- The exact inequalities before rounding the two semiaxes. -/
theorem Ordered.pair_budget (a : Ordered F H d σ Q T) (high : 3.838886 ≤ d) :
    (coeff ballC 3:ℝ) * H 3 + (coeff ballC 5:ℝ) * H 5 ≤ -(ballConst : ℝ) := by
  have e := a.moments
  have q := integrated e.posQ ballQ_sign (by decide : 0 ≤ ballQmul) high
  have t := integrated e.posT ballT_sign (by decide : 0 ≤ ballTmul) high
  have eq := e.ball
  unfold IdentityAt at eq
  apply (pair_le_hol ballC H (by decide +kernel) a.nonneg 3 5 (by decide)).trans
  linarith only [eq, q, t]

theorem Ordered.ellipse (a : Ordered F H d σ Q T) (high : 3.838886 ≤ d)
    (h₃ : H 3 = (g/42)^2) (h₅ : H 5 = (f/2970)^2) :
    (g/0.102803)^2 + (f/7.809937)^2 < 1 := by
  apply joint (A := -(ballConst:ℝ)) (B := (coeff ballC 3:ℝ) * (0.102803/42)^2)
    (C := (coeff ballC 5:ℝ) * (7.809937/2970)^2)
    (by norm_num [ballConst]) (by norm_num [ballConst, ballC, coeff])
    (by norm_num [ballConst, ballC, coeff]) (sq_nonneg _) (sq_nonneg _)
  have he := a.pair_budget high
  rw [h₃, h₅] at he
  convert he using 1
  ring

theorem Ordered.variance_cap (a : Ordered F H d σ Q T) (high : 3.838886 ≤ d) :
    6*H 0-4 < 0.005526739 := by
  have e := a.moments
  have w := keep e.nonneg e.posQ e.posT e.variance varianceQ_sign varianceT_sign
    (by linarith only [high]) (by decide) (by decide) (by decide +kernel)
    0 ((4+0.005526739)/6) (by decide) (by norm_num [varianceConst, varianceC, coeff])
  linarith only [retained w]

#print axioms Ordered.ellipse
#print axioms Ordered.variance_cap
end Bolza.Crossing
