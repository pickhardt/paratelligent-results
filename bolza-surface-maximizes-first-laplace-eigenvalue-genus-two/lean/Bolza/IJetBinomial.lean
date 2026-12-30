import IJetShift

/-! # The two binomial sums for the Rankin–Cohen coefficients -/
namespace Bolza.Crossing.Moment
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def count (i : ℕ) : ℝ := (2*i+2).choose i
def column (i k : ℕ) : ℝ := ((i+1).choose k : ℝ) * ((2*i+2-k).choose (i-k) : ℝ)

theorem vand (m n k : ℕ) :
    (∑ a ∈ range (k+1), (m.choose a : ℝ) * (n.choose (k-a) : ℝ)) =
      ((m+n).choose k : ℝ) := by
  rw [Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => m.choose a * n.choose b)]
  push_cast
  rfl

theorem bins (i : ℕ) : ∑ r ∈ range (i+1), bin i r = count i := by
  unfold bin count
  rw [vand,show i+1+(i+1) = 2*i+2 by omega]

theorem columns (i k : ℕ) (hk : k ≤ i) :
    ∑ r ∈ range (i+1), bin i r * (r.choose k : ℝ) = column i k := by
  rw [show i+1 = k+(i-k+1) by omega,Finset.sum_range_add]
  rw [sum_eq_zero (s := range k) (by
    intro r hr
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hr)]
    simp),zero_add]
  unfold column
  rw [show 2*i+2-k = (i+1-k)+(i+1) by omega,← vand (i+1-k) (i+1) (i-k),mul_sum]
  apply sum_congr rfl
  intro r hr
  have := mem_range.mp hr
  have he : ((i+1).choose (k+r) : ℝ) * ((k+r).choose k : ℝ) =
      ((i+1).choose k : ℝ) * ((i+1-k).choose r : ℝ) := by
    have e := Nat.choose_mul (show k+r ≤ i+1 by omega) (show k ≤ k+r by omega)
    rw [Nat.add_sub_cancel_left] at e
    exact_mod_cast e
  rw [bin,show i-(k+r) = i-k-r by omega,mul_right_comm,he,mul_assoc]

variable {M : Table} (h : Adjoint M)
include h

theorem Adjoint.collapse (i : ℕ) : pairing M i = (-1:ℝ)^i * count i * row M i i 0 := by
  unfold pairing
  rw [← bins,mul_sum,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have e := h.reflect r (i-r)
  have le := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [Nat.add_sub_of_le le] at e
  rw [coef,e]
  conv_rhs => rw [← Nat.add_sub_of_le le, pow_add]
  simp only [Nat.add_sub_of_le le]
  ring

#print axioms Adjoint.collapse
end
end Bolza.Crossing.Moment
