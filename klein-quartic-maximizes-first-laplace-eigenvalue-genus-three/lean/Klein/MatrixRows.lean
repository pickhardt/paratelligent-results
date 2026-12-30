import Count
import Cosine

namespace Klein.Darts
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def coeff (j i : ℕ) := (P.getD j []).getD i (0:ℤ)
def twice (j i : ℕ) : ℤ := coeff j i + 2 + if j = i then 6 else 0
noncomputable def q (j i : ℕ) : ℝ := (twice j i : ℝ)/2

def checkRow (j : ℕ) : Bool :=
  ((List.range 21).map (twice j)).sum == (48:ℤ) &&
    (List.range 21).all (fun i => decide (0 ≤ twice j i ∧ twice j i ≤ 4))
theorem checked : (List.range 21).all checkRow = true := by decide +kernel

theorem details (j : ℕ) (hj : j ∈ range 21) :
    ((List.range 21).map (twice j)).sum = (48:ℤ) ∧
    ∀ i ∈ range 21, 0 ≤ twice j i ∧ twice j i ≤ 4 := by
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr (mem_range.mp hj))
  simpa only [checkRow,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    mem_range,decide_eq_true_eq] using h

theorem translateSum (j n : ℕ) :
    2*(∑ i ∈ range n, q j i) = (((List.range n).map (twice j)).sum : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,List.range_succ,List.map_append,List.sum_append]
    simp [q]
    ring

theorem rowSum (j : ℕ) (hj : j ∈ range 21) : (∑ i ∈ range 21, q j i) = 24 := by
  have h := translateSum j 21
  rw [(details j hj).1] at h
  norm_num at h
  linarith

theorem weights (j : ℕ) (hj : j ∈ range 21) (i : ℕ) (hi : i ∈ range 21) :
    0 ≤ q j i ∧ q j i ≤ 2 := by
  have h : (0:ℝ) ≤ twice j i ∧ (twice j i:ℝ) ≤ 4 := by
    exact_mod_cast (details j hj).2 i hi
  unfold q
  constructor <;> linarith [h.1,h.2]

#print axioms rowSum
end Klein.Darts
