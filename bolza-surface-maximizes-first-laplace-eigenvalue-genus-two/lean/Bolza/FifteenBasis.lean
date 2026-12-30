import FifteenPochhammer
import FifteenCollapse

/-! # One-form crossing polynomials

The indexing follows Kravchuk–Mazáč–Pal (162) with p=i+2. The two
nested ranges enumerate a+b+c=i with c determined by the first two
indices. A forward difference evaluates the inner sum. All statements
in this file hold without a degree cutoff.
-/
namespace Bolza.Crossing
open Finset
noncomputable section

def node (a : ℕ) (x : ℝ) := x + (a:ℝ) * (a+1)

def F (i : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ range (i+1), (∑ b ∈ range (i-a+1), raw i a b) *
    ∏ k ∈ range a, node k x

def weight (i a : ℕ) : ℝ :=
  ((-1:ℝ)^a / (a.factorial:ℝ)^2) *
    (((i+1).choose (a+1) : ℝ)^2 / ((2*i+2).choose (i-a) : ℝ))

theorem compression (i a : ℕ) (ha : a ≤ i) :
    ∑ b ∈ range (i-a+1), raw i a b = weight i a := by
  unfold weight
  rw [← collapse i a ha, mul_sum]
  exact sum_congr rfl fun b hb => raw_eq i a b ha (Nat.le_of_lt_succ (mem_range.mp hb))

theorem expandF (i : ℕ) (x : ℝ) :
    F i x = ∑ a ∈ range (i+1), weight i a * ∏ k ∈ range a, node k x := by
  exact sum_congr rfl fun a ha => congrArg (· * _) (compression i a (Nat.le_of_lt_succ (mem_range.mp ha)))

end
end Bolza.Crossing
