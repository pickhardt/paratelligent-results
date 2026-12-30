import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The common norm of the two monic forms in the reference chart.
The ratio of successive central binomial squares permits rational
telescoping bounds on the tail, both with the same first two asymptotic
terms. This reduces the length of the exact finite computation. -/

namespace Bolza.PeriodNorm
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000

def v (n : ℕ) : ℝ := ((n.centralBinom : ℝ)/4^n)^2

def weight (x : ℝ) : ℝ := 1/(8*x+1) + 1/(8*x+3)
def term (n : ℕ) : ℝ := v n * weight n
def S : ℝ := ∑' n : ℕ, term n

def ratio (x : ℝ) : ℝ := ((2*x+1)/(2*x+2))^2
def low (x : ℝ) : ℝ := x/(4*x+2)
def high (x : ℝ) : ℝ := (2*x+1)/(8*x+8)

theorem v_succ (n : ℕ) : v (n+1) = v n * ratio n := by
  have h : ((n:ℝ)+1) * (n+1).centralBinom = 2*(2*(n:ℝ)+1)*n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold v ratio
  rw [pow_succ (4:ℝ) n, ← mul_pow]
  congr 1
  field_simp
  linear_combination 2 * (4:ℝ)^n * h

private theorem stepLow (x : ℝ) (hx : 0 ≤ x) :
    low x ≤ ratio x * (weight (x+1) + low (x+1)) := by
  unfold low ratio weight
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

private theorem stepHigh (x : ℝ) (hx : 0 ≤ x) :
    ratio x * (weight (x+1) + high (x+1)) ≤ high x := by
  unfold high ratio weight
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem v_le (n : ℕ) : v n ≤ 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [v]
  | succ n ih =>
    rw [v_succ,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
    rw [← sub_nonneg]
    field_simp
    ring_nf
    positivity

def partialSum (n : ℕ) := ∑ j ∈ range (n+1), term j
def lower (n : ℕ) := partialSum n + v n * low n
def upper (n : ℕ) := partialSum n + v n * high n

theorem lower_mono : Monotone lower := by
  apply monotone_nat_of_le_succ
  intro n
  have h := mul_le_mul_of_nonneg_left (stepLow n (Nat.cast_nonneg _)) (show 0 ≤ v n from sq_nonneg _)
  rw [← mul_assoc, ← v_succ, mul_add, ← Nat.cast_succ] at h
  unfold lower
  rw [show partialSum (n+1) = partialSum n + term (n+1) from sum_range_succ _ _, add_assoc]
  exact add_le_add le_rfl h

theorem upper_anti : Antitone upper := by
  apply antitone_nat_of_succ_le
  intro n
  have h := mul_le_mul_of_nonneg_left (stepHigh n (Nat.cast_nonneg _)) (show 0 ≤ v n from sq_nonneg _)
  rw [← mul_assoc, ← v_succ, mul_add, ← Nat.cast_succ] at h
  unfold upper
  rw [show partialSum (n+1) = partialSum n + term (n+1) from sum_range_succ _ _, add_assoc]
  exact add_le_add le_rfl h

private theorem partial_le (n : ℕ) : partialSum n ≤ upper n :=
  le_add_of_nonneg_right (by unfold v high; positivity)

theorem summable : Summable term := by
  apply summable_of_sum_range_le (c := upper 0)
  · intro n
    unfold term v weight
    positivity
  · rintro (_|n)
    · norm_num [upper,partialSum,term,v,weight,high]
    · exact (partial_le n).trans (upper_anti (Nat.zero_le _))

private theorem limit : Tendsto partialSum atTop (𝓝 S) := by
  exact (tendsto_add_atTop_iff_nat 1).mpr summable.hasSum.tendsto_sum_nat

private theorem low_limit : Tendsto lower atTop (𝓝 S) := by
  have h : Tendsto (fun n : ℕ => v n * low n) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t ?_ ?_
    · intro n
      dsimp
      unfold v low
      positivity
    intro n
    apply le_trans _ (v_le n)
    apply mul_le_of_le_one_right (sq_nonneg _)
    unfold low
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  simpa only [add_zero] using limit.add h

theorem enclose (n : ℕ) : lower n ≤ S ∧ S ≤ upper n := by
  constructor
  · exact ge_of_tendsto low_limit (eventually_atTop.2 ⟨n, fun k hk => lower_mono hk⟩)
  · exact le_of_tendsto limit (eventually_atTop.2 ⟨n, fun k hk =>
      (partial_le k).trans (upper_anti hk)⟩)

#print axioms enclose
end
end Bolza.PeriodNorm
