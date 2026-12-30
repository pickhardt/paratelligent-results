import FifteenInteger
import FifteenShift

/-! # Exact polynomial comparison

The same Newton polynomials occur on both sides of the comparison.
The otherwise arbitrary integer lists below are computed witnesses.
The proof includes evaluation at zero, which fixes the scalar term
of each integrated identity independently of the sign test.
-/
namespace Bolza.Crossing
open Finset
set_option maxHeartbeats 1500000

theorem newton_plus (a : ℕ) (u v : List ℤ) (x : ℝ) :
    newton a (plus u v) x = newton a u x + newton a v x := by
  induction u generalizing a v with
  | nil => simp [plus, newton]
  | cons b u ih =>
    cases v with
    | nil => simp [plus, newton]
    | cons c v =>
      rw [plus, newton, ih, newton, newton, Int.cast_add]
      ring

theorem newton_range (a n : ℕ) (f : ℕ → ℤ) (x : ℝ) :
    newton a ((List.range' a n).map f) x =
      ∑ k ∈ range n, (f (a+k) : ℝ) * ∏ j ∈ range k, node (a+j) x := by
  induction n generalizing a with
  | zero => simp [newton]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, newton, ih, sum_range_succ']
    simp only [prod_range_succ', prod_range_zero, Nat.add_zero, mul_one,
      show ∀ k, a+1+k = a+(k+1) from fun k => by omega]
    change _ + node a x * _ = _
    rw [mul_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    ring

theorem row_eval (i : ℕ) (u : ℤ) (x : ℝ) (ok : exactRow i u = true) :
    newton 0 (row i u) x = u * F i x := by
  rw [row, List.range_eq_range', newton_range, expandF, mul_sum]
  apply sum_congr rfl
  intro a ha
  simp only [Nat.zero_add, entry_eq i u ok a (Nat.le_of_lt_succ (mem_range.mp ha)), mul_assoc]

theorem combine_eval (i : ℕ) (u : List ℤ) (x : ℝ) (ok : exactRows i u = true) :
    newton 0 (combine i u) x = hol u (fun j => F (i+j) x) := by
  induction u generalizing i with
  | nil => simp [combine, newton, hol]
  | cons b u ih =>
    simp only [exactRows, Bool.and_eq_true] at ok
    rw [combine, newton_plus, row_eval i b x ok.1, ih _ ok.2, hol]
    simp only [Nat.add_zero, show ∀ k, i+1+k = i+(k+1) from fun k => by omega]

theorem compare {u r p : List ℤ} {m : ℤ} {g : ℝ} (ok : exactRows 0 u = true)
    (hc : combine 0 u = r) (hs : poly p m g = newton 0 r) :
    poly p m g = fun x => hol u (fun i => F i x) := by
  funext x
  rw [hs, ← hc, combine_eval _ _ _ ok]
  simp only [Nat.zero_add]

theorem constant {p r : List ℤ} {m b : ℤ} {g : ℝ}
    (hs : poly p m g = newton 0 r) (h : r.headD 0 = b) : poly p m g 0 = (b:ℝ) := by
  rw [hs, ← h]
  cases r <;> simp [newton, List.headD]

#print axioms compare
end Bolza.Crossing
