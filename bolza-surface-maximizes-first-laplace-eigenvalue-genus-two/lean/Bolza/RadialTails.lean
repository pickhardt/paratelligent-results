import RadialTile
import Mathlib.Analysis.SpecificLimits.Basic

/-! Coefficient sums for analytic continuation and the tail of the
two-variable mirror expansion, as used in §6.2. The Cauchy majorant
here starts at total degree 56. The finite mirror coefficients are
separate from this estimate. -/

namespace Bolza.Radial
noncomputable section
open Finset
set_option maxHeartbeats 2000000

/-- The estimates include the initial coefficient, whose derivative
contribution vanishes. -/
theorem Family.coefficient_sums (t : Family) (w : Channel) (hw : w ∈ t.entries) :
    w.2.length ≤ 11 ∧ ∀ q ∈ w.2,
    (∑ i ∈ range 25, |coeff t.idx q.1 q.2 i|) < 10000 ∧
    (∑ i ∈ range 25, |(i:ℝ)*coeff t.idx q.1 q.2 i|) < 100000 := by
  have size : ∀ v ∈ t.entries, v.2.length ≤ 11 := by cases t <;> decide
  refine ⟨size w hw,?_⟩
  intro q hq
  have hit : q ∈ t.entries.flatMap Prod.snd := List.mem_flatMap.mpr ⟨w,hw,hq⟩
  have ok := List.all_eq_true.mp t.checked q hit
  have h := (checks _ _ _ ok).1
  constructor
  · calc
      _ ≤ ∑ _i ∈ range 25, (20:ℝ) := by
        apply sum_le_sum
        intro i hi
        exact h i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ < 10000 := by norm_num
  · calc
      _ ≤ ∑ _i ∈ range 25, (24:ℝ)*20 := by
        apply sum_le_sum
        intro i hi
        have u := Nat.le_of_lt_succ (mem_range.mp hi)
        have v : (i:ℝ) ≤ 24 := by exact_mod_cast u
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg i)]
        exact mul_le_mul v (h i u) (abs_nonneg _) (by norm_num)
      _ < 100000 := by norm_num

namespace Mirror

/-- The coefficient bound times the number of monomials and the
hyperbolic gradient factor. This also bounds the value terms. -/
def cost (k : ℕ) : ℝ :=
  10^6 * ((k:ℝ)+56) * (k+57) * (18/65)^(k+56) / (18/100)

theorem step (k : ℕ) : cost (k+1) ≤ cost k * (2*(18/65)) := by
  have h : ((k:ℝ)+57) * (k+58) ≤ (k+56)*(k+57)*2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have p : 0 ≤ (18/65:ℝ)^(k+56) := by positivity
  unfold cost
  rw [show k+1+56 = k+56+1 by omega,pow_succ (18/65:ℝ) (k+56),div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by norm_num)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h p]

theorem geometric (k : ℕ) : cost k ≤ cost 0 * (2*(18/65))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact (step k).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem tail :
    Summable cost ∧ (∑' k : ℕ, cost k) < 1/10^18 := by
  have g := (hasSum_geometric_of_lt_one (r := 2*(18/65)) (by norm_num) (by norm_num)).mul_left (cost 0)
  have hs := Summable.of_nonneg_of_le (fun k => show 0 ≤ cost k by unfold cost; positivity)
    geometric g.summable
  refine ⟨hs, (hs.tsum_le_tsum geometric g.summable).trans_lt ?_⟩
  rw [g.tsum_eq]
  norm_num [cost]

end Mirror
#print axioms Family.coefficient_sums
#print axioms Mirror.tail
end
end Bolza.Radial
