import Mathlib.Analysis.SpecificLimits.Normed
import PeriodFinite
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Transport series in the small coefficient box. We use total degree
as the outer index. This order permits an exact comparison with the
rational finite sum for each degree, including mixed terms. -/
namespace Bolza.PC
open Finset
noncomputable section
set_option maxHeartbeats 1500000

structure Parameters where
  b : ℂ
  c : ℂ
  e : ℂ
  hb : ‖b‖ ≤ 0.045
  hc : ‖c‖ ≤ 0.064
  he : ‖e‖ ≤ 0.0135

namespace Parameters
variable (a : Parameters)

def mon (p q r : ℕ) := a.b^p * a.c^q * a.e^r
def contribution (h j p q r : ℕ) :=
    if row (idx j p q r) = h then (coeff j p q r : ℂ) * a.mon p q r else 0
def degree (h j : ℕ) : ℕ → ℂ := layer (a.contribution h j)
def C (h j : ℕ) := ∑' n, a.degree h j n

theorem entry_le (h j p q r : ℕ) :
    ‖a.contribution h j p q r‖ ≤ (quad h j p q r : ℝ) := by
  unfold contribution quad
  split
  · simp only [mon,norm_mul,norm_pow,Complex.norm_ratCast,Rat.cast_mul,
      Rat.cast_abs,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
    rw [← mul_assoc,← mul_assoc]
    have b : ‖a.b‖ ≤ (45:ℝ)/1000 := a.hb.trans (by norm_num)
    have c : ‖a.c‖ ≤ (64:ℝ)/1000 := a.hc.trans (by norm_num)
    have e : ‖a.e‖ ≤ (135:ℝ)/10000 := a.he.trans (by norm_num)
    gcongr
  · simp

theorem degree_le (h j n : ℕ) : ‖a.degree h j n‖ ≤ (maj h j n : ℝ) := by
  simp only [degree,maj,layer,Rat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun q _ => a.entry_le _ _ _ _ _)

theorem degree_zero (h j : ℕ) (hj : j < 2) :
    a.degree h j 0 = (if h = j then 1 else 0) := by
  have k : j = 0 ∨ j = 1 := by omega
  rcases k with rfl|rfl <;>
    norm_num [degree,layer,contribution,mon,coeff,row,idx,shift,rise,eq_comm]

theorem sum_estimate (h j : ℕ) (hh : h < 4) (hj : j < 2)
    (hs : Summable (fun n : ℕ => (maj h j (n+1) : ℝ)))
    (ht : (∑' n : ℕ, (maj h j (n+1) : ℝ)) ≤ (part h j : ℝ) + 71 / (10^10:ℝ)) :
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

#print axioms degree_le
#print axioms sum_estimate
end Parameters
end
end Bolza.PC
