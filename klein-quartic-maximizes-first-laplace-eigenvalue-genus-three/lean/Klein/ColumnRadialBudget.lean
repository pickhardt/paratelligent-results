import ColumnRadial
import Mathlib.Tactic.GCongr
/-! Absolute coefficient sums for the Euclidean derivatives of orders
zero, one and two. The common denominator 10^9 allows each rational term
to be rounded up independently with guaranteed cumulative slack. -/
namespace Klein.Column
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def degree (i j : ℕ) := freq i + 2*j
def Q : ℤ := 10^9

def charge (d i j : ℕ) : ℤ :=
  let p := state (freq i) j
  let a := degree i j
  let num := Q*6*rad i*|p.curr| *(a:ℤ)^d*301^a*1000^d
  let den := D*p.den*1000^a*301^d
  Neg.neg ((-num)/den)

def ledger (d : ℕ) := ∑ i ∈ range 79, ∑ j ∈ range 51, charge d i j

theorem budgets : ledger 0 ≤ 50*Q ∧ ledger 1 ≤ 120*Q ∧ ledger 2 ≤ 900*Q := by
  native_decide

noncomputable section

def rate (d i j : ℕ) := 6 * magnitude i * |coeff (freq i) j| * (degree i j:ℝ)^d *
    (0.301:ℝ)^(degree i j) / (0.301:ℝ)^d

def normBudget (d : ℕ) := ∑ i ∈ range 79, ∑ j ∈ range 51, rate d i j

theorem cover (d i j : ℕ) (hi : i < 79) : (Q:ℝ) * rate d i j ≤ charge d i j := by
  let p := state (freq i) j
  let a := degree i j
  let num := Q*6*rad i*|p.curr| *(a:ℤ)^d*301^a*1000^d
  let den := D*p.den*1000^a*301^d
  have q : 0 < (Q:ℝ) := by norm_num [Q]
  have b := denPos (freq i) j
  have u := Dpos
  have dd : (0:ℝ) < den := by
    unfold den p
    push_cast
    positivity
  have ce : num ≤ charge d i j * den := by
    unfold charge
    change num ≤ -((-num)/den) * den
    rw [neg_mul]
    simpa only [neg_neg] using neg_le_neg (Int.ediv_mul_le (-num) ((Int.cast_pos.mp dd).ne'))
  have h := (bounds i hi).1
  calc
    _ ≤ (Q:ℝ) * (6 * radius i * |coeff (freq i) j| * (a:ℝ)^d * 0.301^a / (0.301:ℝ)^d) := by
      unfold rate a
      gcongr
    _ = (num:ℝ) / den := by
      unfold num den p radius coeff
      rw [abs_div,abs_of_pos b]
      push_cast
      rw [show (0.301:ℝ) = 301/1000 by norm_num, div_pow, div_pow]
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ dd).mpr (by exact_mod_cast ce)

theorem cost {d u : ℕ} (e : ledger d ≤ (u:ℤ) * Q) : normBudget d ≤ u := by
  apply le_of_mul_le_mul_left _ (show 0 < (Q:ℝ) by norm_num [Q])
  rw [normBudget, mul_sum]
  have l : (ledger d:ℝ) ≤ (Q:ℝ) * u := by
    rw [mul_comm]
    exact_mod_cast e
  apply le_trans _ l
  unfold ledger
  push_cast
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  exact sum_le_sum fun j _ => cover d i j (mem_range.mp hi)

theorem euclidean : normBudget 0 ≤ 50 ∧ normBudget 1 ≤ 120 ∧ normBudget 2 ≤ 900 := by
  exact ⟨by simpa using cost (d:=0) (u:=50) budgets.1,
    by simpa using cost (d:=1) (u:=120) budgets.2.1,
    by simpa using cost (d:=2) (u:=900) budgets.2.2⟩

#print axioms euclidean
end
end Klein.Column
