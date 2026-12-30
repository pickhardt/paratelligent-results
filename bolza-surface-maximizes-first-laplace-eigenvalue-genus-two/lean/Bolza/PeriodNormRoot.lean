import PeriodNormTail
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Intervals

/-! Absolute square of the binomial series. We derive its Cauchy
product by pairing complementary indices. This avoids a choice of
square-root branch in the integral for the monic norm. -/
namespace Bolza.PeriodNorm
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

def a (n : ℕ) : ℝ := (n.centralBinom:ℝ)/4^n

theorem a_nonneg (n : ℕ) : 0 ≤ a n := by unfold a; positivity

theorem a_le (n : ℕ) : a n ≤ 1 := by
  apply le_of_sq_le_sq _ (by norm_num)
  change v n ≤ (1:ℝ)^2
  exact (v_le n).trans (by rw [one_pow,div_le_one (by positivity)]
                           exact le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem recurrence (n : ℕ) :
    (2*((n:ℝ)+1))*a (n+1) = (2*n+1)*a n := by
  have h : ((n:ℝ)+1) * (n+1).centralBinom = 2*(2*(n:ℝ)+1)*n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold a
  rw [pow_succ (4:ℝ) n, ← mul_div_assoc, mul_assoc, h]
  ring

private def conv (n : ℕ) : ℝ := ∑ i ∈ range (n+1), a i*a (n-i)

/-- The weights i and n-i give equal sums by the reflection i ↦ n-i. -/
private theorem firstMoment (n : ℕ) :
    (∑ i ∈ range (n+1), 2*(i:ℝ)*a i*a (n-i)) = n * conv n := by
  let f := fun i : ℕ => 2*(i:ℝ)*a i*a (n-i)
  have reflect : (∑ i ∈ range (n+1), f (n-i)) = ∑ i ∈ range (n+1), f i := by
    simpa using sum_range_reflect f (n+1)
  have both : (∑ i ∈ range (n+1), f i) + (∑ i ∈ range (n+1), f (n-i)) =
      2 * n * conv n := by
    unfold conv
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hin := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp [f]
    rw [Nat.sub_sub_self hin,Nat.cast_sub hin]
    ring
  rw [reflect] at both
  change (∑ i ∈ range (n+1), f i) = _
  linarith only [both]

theorem conv_one (n : ℕ) : (∑ i ∈ range (n+1), a i*a (n-i)) = 1 := by
  change conv n = 1
  induction n with
  | zero => norm_num [conv,a]
  | succ n ih =>
    have h := firstMoment (n+1)
    rw [sum_range_succ',Nat.cast_succ] at h
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,Nat.cast_succ,recurrence,
      Nat.succ_sub_succ_eq_sub,add_mul,one_mul,Finset.sum_add_distrib] at h
    rw [firstMoment n,show (∑ i ∈ range (n+1), a i*a (n-i)) = conv n from rfl,ih] at h
    exact mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity) (by linarith only [h])

def kernelTerm (z : ℂ) (n : ℕ) := (a n:ℂ) * z^n

theorem kernel_le (z : ℂ) (n : ℕ) : ‖kernelTerm z n‖ ≤ ‖z‖^n := by
  rw [kernelTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (a_nonneg _),norm_pow]
  exact mul_le_of_le_one_left (by positivity) (a_le n)

theorem kernel_summable {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun i => ‖kernelTerm z i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (kernel_le z)
    (summable_geometric_of_lt_one (norm_nonneg _) hz)

theorem root_square {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' i, kernelTerm z i)^2 = (1-z)⁻¹ := by
  have h := kernel_summable hz
  rw [sq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h h,
    ← tsum_geometric_of_norm_lt_one hz]
  apply tsum_congr
  intro n
  calc
    _ = ((∑ i ∈ range (n+1), a i*a (n-i) : ℝ) : ℂ) * z^n := by
      rw [Complex.ofReal_sum,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [kernelTerm,kernelTerm,Complex.ofReal_mul,mul_mul_mul_comm,←pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by rw [conv_one,Complex.ofReal_one,one_mul]

theorem root_norm {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑' i, kernelTerm z i‖^2 = ‖1-z‖⁻¹ := by
  rw [← norm_pow,root_square hz,norm_inv]

#print axioms root_norm
end
end Bolza.PeriodNorm
