import PeriodLayer
import Mathlib.Analysis.SpecificLimits.Basic

/-! The period column starts at degree one after the constant term
has been removed. The complement of the finite sum starts at degree 21. -/
namespace Bolza.PC
open Finset
set_option maxHeartbeats 1000000

theorem maj_total
    (bc : ∀ (j p q r : ℕ), j < 2 →
      |coeff j p q r| ≤ (6:ℚ)*3^(p+q+r)*((p+q+r).factorial:ℚ) /
        ((p.factorial:ℚ)*q.factorial*r.factorial))
    (h j : ℕ) (hj : j < 2) :
    Summable (fun n : ℕ => (maj h j (n+1) : ℝ)) ∧
      (∑' n : ℕ, (maj h j (n+1) : ℝ)) ≤ (part h j : ℝ) + 71 / (10^10:ℝ) := by
  let f := fun n : ℕ => (maj h j (n+1) : ℝ)
  let t := (147/400 : ℝ)
  have hs := (hasSum_geometric_of_lt_one (show 0 ≤ t by norm_num [t])
    (show t < 1 by norm_num [t])).mul_left (6*t^21)
  have nn (n : ℕ) : 0 ≤ f (n+20) := by
    unfold f
    exact_mod_cast maj_nonneg h j (n+20+1)
  have cap (n : ℕ) : f (n+20) ≤ 6*t^21*t^n := by
    have h0 : f (n+20) ≤ 6*t^(n+20+1) := by
      unfold f t
      have a := (Rat.cast_le (K := ℝ)).mpr (maj_bound bc h j (n+20+1) hj)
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

#print axioms maj_total
end Bolza.PC
