import HSBlocks

/-! # Normal convergence from two ordinary block sums

We only need the discrete sum at +1/4 and the spectral sum at −1/2.
After taking absolute values the signed channel is dominated by
the second of these sums. No joint summability assumption occurs here.
-/
namespace Klein.KMP.Normal
open Finset Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

theorem third {x : ℝ} (hx : 0 ≤ x) : AtThird x := by
  unfold AtThird
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/3:ℝ) < 1)
  obtain ⟨N,hN⟩ := exists_nat_ge x
  filter_upwards [eventually_ge_atTop N] with n hn
  have p : P x (n+1) ≤ P x n := by
    have e : x + (n:ℝ)*(n+1) ≤ (n+1:ℝ)^2 := by
      have le : x ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
      nlinarith
    have f := Nat.factorial_pos n
    rw [P,P,prod_range_succ,Nat.factorial_succ]
    push_cast
    rw [mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity)
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Ppos hx _),
    abs_of_nonneg (show 0 ≤ (1/3:ℝ)^_ from by positivity)]
  rw [pow_succ',← mul_assoc,mul_comm (P x (n+1)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (by positivity)) (by positivity)

theorem Tzero (z : ℂ) : T 0 z = 1/(1-z)^2 := by
  unfold T
  rw [tsum_eq_single 0]
  · simp [P]
  · intro b hb
    have h : P 0 b = 0 := by
      rw [P,prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hb)) (by simp),zero_div]
    rw [h,Complex.ofReal_zero,zero_mul]

theorem spectral_summable {lam : ℕ → ℝ} (h : ∀ n, 0 ≤ lam n) {c : ℕ → ℂ}
    (neg : Summable (fun n => T (lam n) (-1/2) * c n)) {z : ℂ} (hz : ‖z‖ ≤ 1/4) :
    Summable (fun nm : ℕ × ℕ => (crossed nm.2 (lam nm.1):ℂ) * c nm.1 * z^nm.2) := by
  let b (nm : ℕ × ℕ) := envelope (lam nm.1) nm.2 * ‖c nm.1‖
  have row (i : ℕ) : HasSum (fun j => b (i,j)) (4 * ‖T (lam i) (-1/2)*c i‖) := by
    have a := (collect (bound_sum (h i) (third (h i)))).mul_right ‖c i‖
    have hv : 0 ≤ value (lam i) := tsum_nonneg (fun j => mul_nonneg (Ppos (h i) j) (by positivity))
    have e : 4 * ‖T (lam i) (-1/2)*c i‖ = 16/9 * value (lam i) * ‖c i‖ := by
      rw [T_negative, norm_mul,norm_mul,Complex.norm_of_nonneg hv]
      norm_num
      ring
    rw [e]
    exact a
  have sb : Summable b := by
    refine (summable_prod_of_nonneg (f := b) (fun p => mul_nonneg (envelope_pos (h p.1) p.2) (norm_nonneg _))).mpr ?_
    refine ⟨fun i => (row i).summable,?_⟩
    simp_rw [fun i => (row i).tsum_eq]
    exact neg.norm.mul_left 4
  apply Summable.of_norm_bounded b sb
  intro p
  rw [mul_right_comm, norm_mul]
  exact mul_le_mul_of_nonneg_right (major (h p.1) hz p.2) (norm_nonneg _)

theorem discrete_summable {S : ℕ → ℂ}
    (pos : Summable (fun i => D i (1/4) * S i)) {z : ℂ} (hz : ‖z‖ ≤ 1/4) :
    Summable (fun ij : ℕ × ℕ =>
      (discrete (ij.1+ij.2) ij.1:ℂ)*S ij.1*z^(ij.1+ij.2)) := by
  let b (ij : ℕ × ℕ) :=
    discrete (ij.1+ij.2) ij.1 * (1/4:ℝ)^(ij.1+ij.2) * ‖S ij.1‖
  have row (i : ℕ) : HasSum (fun j => b (i,j)) ‖D i (1/4)*S i‖ := by
    rw [D_positive,norm_mul,Complex.norm_of_nonneg (tsum_nonneg
      (fun j => mul_nonneg (nonnegD _ _) (by positivity)))]
    exact (summableD i).hasSum.mul_right ‖S i‖
  have sb : Summable b := by
    refine (summable_prod_of_nonneg (f := b) (fun p => mul_nonneg
      (mul_nonneg (nonnegD _ _) (by positivity)) (norm_nonneg _))).mpr ?_
    refine ⟨fun i => (row i).summable,?_⟩
    simp_rw [fun i => (row i).tsum_eq]
    exact pos.norm
  apply Summable.of_norm_bounded b sb
  intro p
  rw [mul_right_comm,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg (nonnegD _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (nonnegD _ _)) (norm_nonneg _)

#print axioms spectral_summable
#print axioms discrete_summable
end
end Klein.KMP.Normal
