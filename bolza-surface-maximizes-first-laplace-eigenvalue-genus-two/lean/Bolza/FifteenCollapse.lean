import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! # Summing the inner coefficient in the genus-two crossing polynomial

The alternating binomial transform of the shifted column of Pascal's
triangle is itself a binomial coefficient. This removes one summation
from each coefficient without a restriction on the degree.
-/
namespace Bolza.Crossing
open Finset

/-- Taking a forward difference lowers the lower index by one. -/
theorem alternatingShift (n t k : ℕ) :
    (∑ b ∈ range (n + 1), (n.choose b : ℝ) *
      ((-1 : ℝ)^b * ((t + (n-b)).choose (k+n) : ℝ))) = (t.choose k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ_mul (fun b j => (-1:ℝ)^b * ((t+j).choose (k+(n+1)) : ℝ)) n,
      ← sum_add_distrib, ← ih]
    apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    rw [show t + (n+1-b) = t + (n-b) + 1 by omega, ← Nat.add_assoc k n 1,
      Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

/-- All terms of the shifted column with `b > m` vanish. -/
private theorem alternatingCut (n m : ℕ) (hm : m ≤ n) :
    (∑ b ∈ range (m + 1), (n.choose b : ℝ) *
      ((-1 : ℝ)^b * ((n + (n-b)).choose (n-m+n) : ℝ))) = (n.choose m : ℝ) := by
  rw [← Nat.choose_symm hm, ← alternatingShift n n (n-m)]
  apply sum_subset (range_mono (Nat.succ_le_succ hm))
  intro b hb hmb
  simp only [mem_range] at hb hmb
  rw [Nat.choose_eq_zero_of_lt (show n + (n-b) < n-m+n by omega)]
  simp

private theorem term (n m b : ℕ) (hm : m ≤ n) (hb : b ≤ m) :
    (-1:ℝ)^b * ((n-b).choose (n-m) : ℝ) * (n.choose b : ℝ)^2 /
        ((n+n).choose b : ℝ) * ((n+n).choose m : ℝ)
      = (n.choose m : ℝ) * ((n.choose b : ℝ) *
          ((-1:ℝ)^b * ((n+(n-b)).choose (n-m+n) : ℝ))) := by
  have d : ((n+n).choose b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show b ≤ n+n by omega)).ne'
  have p : ((n-b).choose (n-m) : ℝ) * (n.choose b : ℝ) =
      (n.choose m : ℝ) * (m.choose b : ℝ) := by
    rw [Nat.choose_symm_of_eq_add (show n-b = (n-m) + (m-b) by omega), mul_comm]
    exact_mod_cast (Nat.choose_mul hm hb).symm
  have q : ((n+n).choose m : ℝ) * (m.choose b : ℝ) =
      ((n+n).choose b : ℝ) * ((n+(n-b)).choose (n-m+n) : ℝ) := by
    rw [Nat.choose_symm_of_eq_add (show n+(n-b) = (n-m+n)+(m-b) by omega),
      show n+(n-b) = n+n-b by omega]
    exact_mod_cast Nat.choose_mul (show m ≤ n+n by omega) hb
  rw [div_mul_eq_mul_div, div_eq_iff d]
  calc
    _ = ((-1:ℝ)^b * (n.choose b : ℝ)) *
      (((n-b).choose (n-m) : ℝ) * (n.choose b : ℝ)) * ((n+n).choose m : ℝ) := by ring
    _ = ((-1:ℝ)^b * (n.choose b : ℝ)) * (n.choose m : ℝ) *
      (((n+n).choose m : ℝ) * (m.choose b : ℝ)) := by rw [p]; ring
    _ = _ := by rw [q]; ring

private theorem column (n m : ℕ) (hm : m ≤ n) :
    (∑ b ∈ range (m+1), (-1:ℝ)^b * ((n-b).choose (n-m) : ℝ) *
       (n.choose b : ℝ)^2 / ((n+n).choose b : ℝ)) =
      (n.choose (n-m) : ℝ)^2 / ((n+n).choose m : ℝ) := by
  have d : ((n+n).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show m ≤ n+n by omega)).ne'
  rw [eq_div_iff d, Nat.choose_symm hm, sq, sum_mul]
  conv_rhs => rhs; rw [← alternatingCut n m hm]
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  exact term n m b hm (Nat.le_of_lt_succ (mem_range.mp hb))

/-- Closed coefficient for the genus-two crossing polynomial. -/
theorem collapse (i a : ℕ) (ha : a ≤ i) :
    (∑ b ∈ Finset.range (i-a+1), (-1:ℝ)^b * ((i+1-b).choose (a+1) : ℝ) *
      ((i+1).choose b : ℝ)^2 / ((2*i+2).choose b : ℝ)) =
      ((i+1).choose (a+1) : ℝ)^2 / ((2*i+2).choose (i-a) : ℝ) := by
  have e := column (i+1) (i-a) (by omega)
  rwa [show i+1-(i-a) = a+1 by omega, show i+1+(i+1) = 2*i+2 by omega] at e

#print axioms collapse
end Bolza.Crossing
