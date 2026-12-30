import FourteenWideSeries
import FourteenWideTail
import FourteenWideFinite

namespace Bolza.PC.Wide.Parameters
open Finset
noncomputable section
set_option maxHeartbeats 2500000
variable (a : Wide.Parameters)
theorem sum_estimate (h j : ℕ) (hh : h < 4) (hj : j < 2)
    (hs : Summable (fun n : ℕ => (maj h j (n+1) : ℝ)))
    (ht : (∑' n : ℕ, (maj h j (n+1) : ℝ)) ≤ (part h j : ℝ) + 8 / (10^5:ℝ)) :
    HasSum (a.degree h j) (a.C h j) ∧
    ‖a.C h j - (if h = j then 1 else 0)‖ ≤ (eps h j : ℝ) := by
  have he : ∀ n : ℕ, ‖a.degree h j (n+1)‖ ≤ (maj h j (n+1) : ℝ) :=
    fun _ => a.degree_le _ _ _
  have hs' : Summable (fun n : ℕ => ‖a.degree h j (n+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hs
  have t : Summable (fun n : ℕ => a.degree h j (n+1)) :=
    Summable.of_norm_bounded _ hs he
  have u : HasSum (a.degree h j) (a.C h j) :=
    ((summable_nat_add_iff 1).mp t).hasSum
  refine ⟨u,?_⟩
  have v := (hasSum_nat_add_iff' 1).mpr u
  rw [sum_range_one,a.degree_zero _ _ hj] at v
  rw [← v.tsum_eq]
  have k := (Rat.cast_le (K:=ℝ)).mpr (part_cap h j hh hj)
  push_cast at k
  exact (norm_tsum_le_tsum_norm hs').trans ((hs'.tsum_le_tsum he hs).trans (ht.trans k))


theorem enclosure (h j : ℕ) (hh : h < 4) (hj : j < 2) :
    ‖a.C h j - (if h = j then 1 else 0)‖ ≤ (eps h j : ℝ) :=
  (a.sum_estimate h j hh hj (maj_total h j hj).1 (maj_total h j hj).2).2

#print axioms enclosure
end
end Bolza.PC.Wide.Parameters
