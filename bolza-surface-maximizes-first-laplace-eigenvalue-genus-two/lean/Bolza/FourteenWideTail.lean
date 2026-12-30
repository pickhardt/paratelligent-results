import FourteenWideBase
import FourteenRise
import PeriodLayer
import Mathlib.Analysis.SpecificLimits.Basic

/-! The improved rising-factorial estimate makes the geometric ratio
(19/10)(0.083+0.172+0.041) = 703/1250. Every omitted layer after the
first twenty is bounded uniformly in the row and column. -/
namespace Bolza.PC.Wide
open Finset
set_option maxHeartbeats 1500000

theorem maj_nonneg (h j n : ℕ) : 0 ≤ maj h j n := by
  unfold maj layer
  apply sum_nonneg
  intro p _
  apply sum_nonneg
  intro q _
  unfold quad
  split <;> positivity

theorem maj_bound (h j n : ℕ) (hj : j < 2) : maj h j n ≤ (6:ℚ) * (703/1250:ℚ)^n := by
  rw [show (703/1250:ℚ) = (19/10) * (83/1000 + (172/1000 + 41/1000)) by norm_num,
    mul_pow, ← mul_assoc, ← layer_multinomial]
  unfold maj layer
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  have hn : p + q + (n-p-q) = n := by
    have := mem_range.mp hp
    have := mem_range.mp hq
    omega
  have a := wide_coeff j p q (n-p-q) hj
  rw [hn] at a
  unfold quad
  split
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity))
        (by positivity)) (by positivity)
  · positivity

theorem maj_total (h j : ℕ) (hj : j < 2) :
    Summable (fun n : ℕ => (maj h j (n+1) : ℝ)) ∧
      (∑' n : ℕ, (maj h j (n+1) : ℝ)) ≤ (part h j : ℝ) + 8 / (10^5:ℝ) := by
  let f := fun n : ℕ => (maj h j (n+1) : ℝ)
  let t := (703/1250 : ℝ)
  have hs := (hasSum_geometric_of_lt_one (show 0 ≤ t by norm_num [t])
    (show t < 1 by norm_num [t])).mul_left (6*t^21)
  have nn (n : ℕ) : 0 ≤ f (n+20) := by
    unfold f
    exact_mod_cast maj_nonneg h j (n+20+1)
  have cap (n : ℕ) : f (n+20) ≤ 6*t^21*t^n := by
    have h0 : f (n+20) ≤ 6*t^(n+20+1) := by
      unfold f t
      have a := (Rat.cast_le (K := ℝ)).mpr (maj_bound h j (n+20+1) hj)
      push_cast at a
      exact a
    rwa [show n+20+1 = 21+n by omega, pow_add, ← mul_assoc] at h0
  have ht := Summable.of_nonneg_of_le nn cap hs.summable
  have he : Summable f := (summable_nat_add_iff 20).mp ht
  refine ⟨he, ?_⟩
  change (∑' n : ℕ, f n) ≤ _
  rw [← he.sum_add_tsum_nat_add 20]
  apply add_le_add
  · unfold part f
    rw [Rat.cast_sum]
  · refine (ht.tsum_le_tsum cap hs.summable).trans ?_
    rw [hs.tsum_eq]
    norm_num [t]

#print axioms maj_bound
#print axioms maj_total
end Bolza.PC.Wide
