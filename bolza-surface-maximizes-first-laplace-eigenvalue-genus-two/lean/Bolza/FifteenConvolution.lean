import FifteenSphereDefs
import Mathlib.Algebra.Polynomial.Coeff

/-! # Squaring a binary form contracts the Bombieri norm

For each output index k the convolution sums over the pairs i+j=k.
The natural weights on this diagonal are the products of the two
binomial coefficients. Their sum is the binomial coefficient in
degree 2D, as seen by multiplying two copies of (1+X)^D. Thus
weighted Cauchy–Schwarz on each diagonal gives the exact constant.
-/
namespace Bolza.Crossing
open Finset
set_option maxHeartbeats 1500000

private def strip (D k : ℕ) : Finset ℕ :=
  (range (D+1)).filter (fun i => i ≤ k ∧ k-i ≤ D)

private theorem reindex {M : Type*} [AddCommMonoid M] (D : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ range (2*D+1), ∑ i ∈ strip D k, f i (k-i)) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (D+1), f i j := by
  rw [sum_sigma', ← sum_product']
  refine sum_nbij' (fun a => (a.2, a.1-a.2)) (fun b => ⟨b.1+b.2, b.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,i⟩ h
    simp only [mem_sigma, strip, mem_filter, mem_range, mem_product] at *
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, strip, mem_filter, mem_range, mem_product] at *
    omega
  · rintro ⟨k,i⟩ h
    simp only [mem_sigma, strip, mem_filter] at h
    simp [Nat.add_sub_of_le h.2.2.1]
  · rintro ⟨i,j⟩ _
    simp
  · intros; rfl

theorem form_conv (D : ℕ) (c : ℕ → ℂ) (u v : ℂ) :
    form (2*D) (conv D c) u v = (form D c u v)^2 := by
  unfold form
  rw [sq, sum_mul_sum, ← reindex]
  apply sum_congr rfl
  intro k _
  unfold conv
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  simp only [mem_filter, mem_range] at hi
  unfold mono
  rw [show 2*D-k = (D-i)+(D-(k-i)) by omega, pow_add,
    show v^k = v^i*v^(k-i) by rw [← pow_add, Nat.add_sub_of_le hi.2.1]]
  ring

open Polynomial in
private theorem weights (D k : ℕ) :
    ((2*D).choose k : ℝ) =
      ∑ i ∈ strip D k, (D.choose i : ℝ) * (D.choose (k-i) : ℝ) := by
  rw [← coeff_X_add_one_pow ℝ, two_mul, pow_add, coeff_mul]
  simp only [coeff_X_add_one_pow]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (D.choose i : ℝ) * (D.choose j : ℝ))]
  symm
  apply sum_subset
  · intro i hi
    simp only [strip, mem_range, mem_filter] at *
    omega
  · intro i hi hx
    simp only [strip, mem_range, mem_filter] at *
    by_cases h : D < i
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [Nat.choose_eq_zero_of_lt (show D < k-i by omega)]

private theorem single_diag (D k : ℕ) (c : ℕ → ℂ) :
    ‖conv D c k‖^2 / ((2*D).choose k : ℝ) ≤
      ∑ i ∈ strip D k, (‖c i‖^2 / (D.choose i:ℝ)) *
        (‖c (k-i)‖^2 / (D.choose (k-i):ℝ)) := by
  have hw (i : ℕ) (hi : i ∈ strip D k) :
      0 < (D.choose i : ℝ) * (D.choose (k-i) : ℝ) := by
    simp only [strip, mem_filter, mem_range] at hi
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ hi.1)))
      (Nat.cast_pos.mpr (Nat.choose_pos hi.2.2))
  have h := norm_sum_le (strip D k) (fun i => c i * c (k-i))
  refine le_trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)) ?_
  rw [weights]
  refine (sq_sum_div_le_sum_sq_div _ (fun i => ‖c i * c (k-i)‖) hw).trans_eq ?_
  apply sum_congr rfl
  intro i _
  rw [norm_mul, mul_pow, div_mul_div_comm]

theorem bomb_conv (D : ℕ) (c : ℕ → ℂ) : bomb (2*D) (conv D c) ≤ (bomb D c)^2 := by
  unfold bomb
  rw [sq, sum_mul_sum, ← reindex]
  exact sum_le_sum fun k _ => single_diag D k c

#print axioms form_conv
#print axioms bomb_conv
end Bolza.Crossing
