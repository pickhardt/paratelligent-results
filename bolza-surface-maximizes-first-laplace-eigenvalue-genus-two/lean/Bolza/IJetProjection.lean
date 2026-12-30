import IJetWeight

/-! # Projecting scalar moments onto Rankin–Cohen brackets

The formula is a finite identity, independent of the existence or
convergence of any spectral decomposition. -/
namespace Bolza.Crossing.Moment
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000

variable {M : Table} (h : Adjoint M)
include h

theorem Adjoint.last (i : ℕ) : row M i i 0 =
    ∑ k ∈ range (i+1), fac i * column i k * ((-1:ℝ)^k * (diag M (i-k) / fac (i-k))) := by
  let f := fun m => diag M m / fac m
  have e : row M i i 0 = ∑ s ∈ range (i+1), ∑ k ∈ range (i+1),
      fac i * (bin i s * (s.choose k : ℝ)) * ((-1:ℝ)^k * f (i-k)) := by
    apply sum_congr rfl
    intro s hs
    have le := Nat.le_of_lt_succ (mem_range.mp hs)
    have a : (-1:ℝ)^s * (-1:ℝ)^s = 1 := by rw [← mul_pow];norm_num
    rw [h.difference i s le,coef,diff_long _ _ _ le,mul_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold f
    linear_combination (bin i s * fac i * ((s.choose k : ℝ) * ((-1:ℝ)^k *
      (diag M (i-k) / fac (i-k))))) * a
  rw [e,sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← columns i k (Nat.le_of_lt_succ (mem_range.mp hk)),mul_sum,sum_mul]

theorem Adjoint.project (i : ℕ) :
    (factor i / 2^i)^2 * pairing M i = ∑ m ∈ range (i+1), weight i m * diag M m := by
  rw [h.collapse,h.last,mul_sum,mul_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [show i+1-1-k = i-k by omega,← match_weight i k (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

#print axioms Adjoint.project
end
end Bolza.Crossing.Moment
