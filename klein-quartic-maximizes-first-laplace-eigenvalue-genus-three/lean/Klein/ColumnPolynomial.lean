import ColumnSweepLink
import Mathlib.Algebra.BigOperators.Intervals

/-! Soundness of truncated convolution. An array denotes a sequence
continued by zeros. The implementation visits only the support interval
of each coefficient and stops at degree 119. -/
namespace Klein.Column
open Finset
noncomputable section
set_option maxHeartbeats 1400000

variable {p : ℕ → ℂ} (h : ParamOk p)

def row (a : P) (i : ℕ) := exactValue h (polyCoeff a i)

private theorem zero_val : exactValue h (0:Ball) = 0 := by
  change exactValue h (Ball.lit 0 0) = 0
  rw [lit_coordinate]
  apply Complex.ext <;> simp

theorem row_end (a : P) (i : ℕ) (hi : a.size ≤ i) : row h a i = 0 := by
  simp only [row,polyCoeff,Array.getElem?_eq_none hi,Option.getD,zero_val]

theorem row_add (a b : P) (n : ℕ) :
    row h (addP a b) n = row h a n + row h b n := by
  by_cases u : n < max a.size b.size
  · simp only [row,addP,polyCoeff,Array.getElem?_ofFn,dif_pos u,Option.getD,exact_add]
  · rw [row_end h _ _ (by simp [addP]; omega), row_end h a _ (by omega),
      row_end h b _ (by omega),add_zero]

private theorem fold_sum (f : ℕ → Ball) (l n : ℕ) :
    exactValue h ((List.range' l n).foldl (fun v k => v + f k) 0) =
      ∑ i ∈ range n, exactValue h (f (l+i)) := by
  induction n with
  | zero => simpa using zero_val h
  | succ n ih =>
    rw [List.range'_1_concat,List.foldl_append,sum_range_succ]
    simp only [List.foldl_cons,List.foldl_nil,exact_add,ih]

private theorem fold_interval (f : ℕ → Ball) (l u : ℕ) :
    exactValue h (Id.run do
      let mut s : Ball := 0
      for i in [l:u] do s := s + f i
      return s) = ∑ i ∈ Ico l u, exactValue h (f i) := by
  simp only [Std.Range.forIn_eq_forIn_range',pure_bind,List.forIn_pure_yield_eq_foldl,
    Std.Range.size,Nat.add_sub_cancel,Nat.div_one,sum_Ico_eq_sum_range]
  exact fold_sum h f l (u-l)

theorem row_mul (a b : P) (n : ℕ) (hn : n < depth) :
    row h (mulP a b) n = ∑ i ∈ range (n+1), row h a i * row h b (n-i) := by
  let f := fun i => polyCoeff a i * polyCoeff b (n-i)
  let lo := n+1-b.size
  let hi := min a.size (n+1)
  by_cases ok : n < min depth (a.size+b.size-1)
  · have z : row h (mulP a b) n = ∑ i ∈ Ico lo hi, exactValue h (f i) := by
      simp only [row,mulP,polyCoeff,Array.getElem?_ofFn,dif_pos ok,Option.getD]
      exact fold_interval h f lo hi
    rw [z]
    simp only [f,exact_mul]
    change (∑ i ∈ Ico lo hi, row h a i * row h b (n-i)) = _
    apply sum_subset
    · intro i h
      simp only [mem_Ico,lo,hi] at h
      exact mem_range.mpr (by omega)
    · intro i h k
      simp only [mem_Ico,lo,hi] at k
      have := mem_range.mp h
      by_cases j : i < a.size
      · rw [row_end _ b _ (by omega),mul_zero]
      · rw [row_end _ a _ (by omega),zero_mul]
  · rw [row_end h (mulP a b) n (by simp only [mulP,Array.size_ofFn]; omega)]
    symm
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    by_cases j : i < a.size
    · rw [row_end _ b _ (by omega),mul_zero]
    · rw [row_end _ a _ (by omega),zero_mul]

#print axioms row_mul
end
end Klein.Column
