import BoxReference
import ForcingTrace

/-! A systolic trace bound excludes closely spaced lifts of a short axis.
Multiplying on the right by a power of the primitive translation balances
the absolute diagonal entries. This works for either sign of their product. -/
namespace Klein.Core.Cylinder
open Real Klein.Fix
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

private theorem decays {L : ℝ} (hL : 0 < L) (d : ℝ) :
    ∃ n : ℤ, |d * exp (-(n:ℝ)*L/2)| < 1 := by
  obtain ⟨n, hn⟩ := exists_int_gt (2 * |d| / L)
  have u := (div_lt_iff₀ hL).mp hn
  refine ⟨n, ?_⟩
  rw [abs_mul, abs_of_pos (exp_pos _), neg_mul, neg_div, exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (exp_pos _)).mpr
  linarith only [u, add_one_le_exp ((n:ℝ)*L/2)]

/-- The signed trace is allowed to vary with the choice of lift in SL₂. -/
theorem balance {L a d : ℝ} (hL : 0 < L)
    (h : ∀ n : ℤ, 2 * cosh (3.92932 / 2) ≤
      |a * exp ((n:ℝ)*L/2) + d * exp (-(n:ℝ)*L/2)|) :
    cosh (3.92932 / 2) ≤ √|a*d| * cosh (L/4) := by
  have large : 1 < 2 * cosh (3.92932 / 2) := by
    linarith only [one_le_cosh (3.92932 / 2)]
  have ha : 0 < |a| := by
    apply abs_pos.mpr
    intro e
    obtain ⟨n,hn⟩ := decays hL d
    have p := h n
    rw [e, zero_mul, zero_add] at p
    exact (not_le.mpr hn) (large.le.trans p)
  have hd : 0 < |d| := by
    apply abs_pos.mpr
    intro e
    obtain ⟨n,hn⟩ := decays hL a
    have p := h (-n)
    rw [e, zero_mul, add_zero, Int.cast_neg] at p
    exact (not_le.mpr hn) (large.le.trans p)
  let x := (log |d| - log |a|) / L
  let n := round x
  let u := (x - (n:ℝ))*L/2
  let v := (log |a| + log |d|)/2
  have eqx : x*L = log |d| - log |a| := div_mul_cancel₀ _ hL.ne'
  have hu : cosh u ≤ cosh (L/4) := by
    rw [cosh_le_cosh, abs_of_pos (by positivity : 0 < L/4)]
    dsimp only [u, n]
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right (abs_sub_round x) hL.le]
  have ev : exp v = √|a*d| := by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [sq_sqrt (abs_nonneg _)]
    rw [sq, ← exp_add, show v+v = log |a| + log |d| by unfold v; ring,
      exp_add, exp_log ha, exp_log hd, abs_mul]
  have eq₁ : exp v * exp (-u) = |a| * exp ((n:ℝ)*L/2) := by
    rw [← exp_add, show v + -u = log |a| + (n:ℝ)*L/2 by
      unfold v u; linarith only [eqx], exp_add, exp_log ha]
  have eq₂ : exp v * exp u = |d| * exp (-(n:ℝ)*L/2) := by
    rw [← exp_add, show v + u = log |d| + -(n:ℝ)*L/2 by
      unfold v u; linarith only [eqx], exp_add, exp_log hd]
  have k := (h n).trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), ← eq₁, ← eq₂] at k
  rw [← ev]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (exp_pos v).le)
  rw [cosh_eq u]
  linarith only [k]

private theorem interval_le {a b : B} {s t : ℝ} (ha : a.Has s) (hb : b.Has t)
    (ok : (a.ok && b.ok && decide (a.h ≤ b.l)) = true) : s ≤ t := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact le_of_mul_le_mul_right
    ((ha ok.1.1).2.trans ((Int.cast_le.mpr ok.2).trans (hb ok.1.2).1)) unit_pos

theorem margin {L : ℝ} (hL : 0 < L) (cap : L ≤ 3.936) :
    cosh 1.48 * cosh (L/4) < cosh (3.92932/2) := by
  have a : cosh 1.48 ≤ 2.32 := by
    have p := interval_le (B.rat_has 148 100).cosh (B.rat_has 232 100) (by decide +kernel)
    convert p using 2 <;> norm_num
  have b : cosh (L/4) ≤ 1.53 := by
    refine le_trans (b := cosh 0.984) ?_ ?_
    · rw [cosh_le_cosh, abs_of_pos (by positivity : 0 < L/4)]
      linarith only [cap, le_abs_self (0.984:ℝ)]
    have p := interval_le (B.rat_has 984 1000).cosh (B.rat_has 153 100) (by decide +kernel)
    convert p using 2 <;> norm_num
  have c : cosh 1.9632 ≤ cosh (3.92932/2) := by
    rw [cosh_le_cosh, abs_of_pos (by norm_num : (0:ℝ) < 1.9632)]
    exact le_trans (by norm_num) (le_abs_self _)
  linarith only [mul_le_mul a b (cosh_pos _).le (by norm_num), c, Forcing.floorTrace]

theorem diagonal {L a d : ℝ} {z : Box.Point} (ref : Box.Reference L z)
    (h : ∀ n : ℤ, 2 * cosh (3.92932 / 2) ≤
      |a * exp ((n:ℝ)*L/2) + d * exp (-(n:ℝ)*L/2)|) :
    cosh 1.48 ^ 2 < |a*d| := by
  have hL : 0 < L := by linarith only [ref.bounds.1]
  have cap : L ≤ 3.936 := by linarith only [ref.bounds.2]
  have u := lt_of_mul_lt_mul_right ((margin hL cap).trans_le (balance hL h)) (cosh_pos _).le
  simpa only [sq_sqrt (abs_nonneg _)] using
    pow_lt_pow_left₀ u (cosh_pos _).le (by decide : 2 ≠ 0)

#print axioms diagonal
end
end Klein.Core.Cylinder
