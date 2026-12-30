import Signs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Short curves, numbered from zero. All decimals below denote exact reals.
The weights may be negative. There is no assumption that a tail sum is positive. -/
namespace Klein
open Finset
set_option maxHeartbeats 1000000

structure Row (l : ℕ → ℝ) (cut bound : ℝ) where
  w : ℕ → ℝ
  N : ℕ
  enough : 19 ≤ N
  lower : bound < ∑ i ∈ range N, w i
  cap : ∀ i, w i ≤ 1
  tail : ∀ i, cut ≤ l i → w i ≤ 0

variable {l : ℕ → ℝ} {r b : ℝ}

/-- Dropping the part of a row starting at a cutoff can only increase its sum. -/
theorem Row.truncate (a : Row l r b) (sorted : Monotone l) {k : ℕ}
    (hk : k ≤ 19) (h : r ≤ l k) : b < ∑ i ∈ range k, a.w i := by
  have step : ∀ m, k ≤ m → (∑ i ∈ range m, a.w i) ≤ ∑ i ∈ range k, a.w i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      rw [sum_range_succ]
      exact (add_le_of_nonpos_right (a.tail j (h.trans (sorted hj)))).trans ih
  exact a.lower.trans_le (step a.N (hk.trans a.enough))

theorem Row.prefix (a : Row l r b) (k : ℕ) : (∑ i ∈ range k, a.w i) ≤ (k : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ range k, (1 : ℝ) := sum_le_sum fun i _ => a.cap i
    _ = _ := by simp

theorem Row.locate (a : Row l r b) (sorted : Monotone l) (k : ℕ)
    (hk : k ≤ 19) (hb : (k : ℝ) ≤ b) : l k < r := by
  by_contra! h
  exact not_le_of_gt (a.truncate sorted hk h) ((a.prefix k).trans hb)

structure Rows (l : ℕ → ℝ) where
  sorted : Monotone l
  a : Row l 4.09 16.51
  b : Row l 4.12 17.15
  c : Row l 4.19 18.09
  a400 : ∀ i, 4 ≤ l i → a.w i ≤ 0.470
  a404 : ∀ i, 4.04 ≤ l i → a.w i ≤ 0.234
  b400 : ∀ i, 4 ≤ l i → b.w i ≤ 0.526
  b408 : ∀ i, 4.08 ≤ l i → b.w i ≤ 0.142

theorem lastTwo (a : Row l r b) (sorted : Monotone l) (hc : r ≤ l 18)
    {u v : ℝ} (cap : ∀ i, u ≤ l i → a.w i ≤ v) (tight : 16+2*v < b) :
    l 16 < u := by
  by_contra! h
  have h' := cap 17 (h.trans (sorted (by decide : 16 ≤ 17)))
  have t := a.truncate sorted (by decide : 18 ≤ 19) hc
  rw [sum_range_succ, sum_range_succ] at t
  have p := a.prefix 16
  norm_num at p
  linarith only [t,p,h',cap 16 h,tight]

theorem orderStatistics (a : Rows l) :
    l 16 < 4.09 ∧ l 17 < 4.12 ∧ l 18 < 4.19 ∧ l 16 + l 17 + l 18 < 12.27 := by
  have x := a.a.locate a.sorted 16 (by decide) (by norm_num)
  have y := a.b.locate a.sorted 17 (by decide) (by norm_num)
  have z := a.c.locate a.sorted 18 (by decide) (by norm_num)
  refine ⟨x,y,z,?_⟩
  rcases lt_or_ge (l 18) 4.09 with h | h
  · linarith [a.sorted (by decide : 17 ≤ 18)]
  rcases lt_or_ge (l 18) 4.12 with k | k
  · have t := lastTwo a.a a.sorted h a.a404 (by norm_num)
    rcases lt_or_ge (l 17) 4.09 with u | u
    · linarith
    have e := a.a.truncate a.sorted (by decide : 17 ≤ 19) u
    rw [sum_range_succ] at e
    have p := a.a.prefix 16
    norm_num at p
    rcases lt_or_ge (l 16) 4 with v | v
    · linarith
    have bad := a.a400 16 v
    linarith only [p,bad,e]
  have t := lastTwo a.b a.sorted k a.b400 (by norm_num)
  have s : l 17 < 4.08 := by
    by_contra! hn
    have e := a.b.truncate a.sorted (by decide : 18 ≤ 19) k
    rw [sum_range_succ] at e
    have p := a.b.prefix 17
    norm_num at p
    have bad := a.b408 17 hn
    linarith only [e,p,bad]
  linarith

/-- Any three distinct entries among the first nineteen, listed in index order. -/
theorem tripleUpper (a : Rows l) {i j k : ℕ} (ij : i < j) (jk : j < k) (hk : k < 19) :
    l i + l j + l k < 12.27 :=
  lt_of_le_of_lt (add_le_add (add_le_add (a.sorted (show i ≤ 16 by omega))
    (a.sorted (show j ≤ 17 by omega))) (a.sorted (show k ≤ 18 by omega)))
    (orderStatistics a).2.2.2

#print axioms orderStatistics
#print axioms tripleUpper
end Klein
