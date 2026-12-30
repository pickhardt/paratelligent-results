import FifteenBasis

/-! # Integer arithmetic for the change of basis

An entry in row i is the signed dual coefficient u times the
coefficient of the Newton product of order a in F i. The check
multiplies back by the full denominator. No divisibility of the
input coefficients is assumed. Using factorials keeps computation
of binomial coefficients linear in their upper index.
-/
namespace Bolza.Crossing
set_option maxHeartbeats 1800000

def bin (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)
def top (i a : ℕ) (u : ℤ) := u * (-1)^a * (bin (i+1) (a+1) : ℤ)^2
def bot (i a : ℕ) := a.factorial^2 * bin (2*i+2) (i-a)
def entry (i : ℕ) (u : ℤ) (a : ℕ) : ℤ := top i a u / (bot i a : ℤ)
def row (i : ℕ) (u : ℤ) := (List.range (i+1)).map (entry i u)

def exactRow (i : ℕ) (u : ℤ) : Bool :=
  (List.range (i+1)).all fun a =>
    decide (entry i u a * (bot i a : ℤ) = top i a u)

def exactRows (i : ℕ) : List ℤ → Bool
  | [] => true
  | u :: us => exactRow i u && exactRows (i+1) us

def plus : List ℤ → List ℤ → List ℤ
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a+b) :: plus u v

def combine (i : ℕ) : List ℤ → List ℤ
  | [] => []
  | u :: us => plus (row i u) (combine (i+1) us)

theorem entry_eq (i : ℕ) (u : ℤ) (ok : exactRow i u = true) (a : ℕ) (ha : a ≤ i) :
    (entry i u a : ℝ) = (u:ℝ) * weight i a := by
  have h := of_decide_eq_true (List.all_eq_true.mp ok a (List.mem_range.mpr (Nat.lt_succ_of_le ha)))
  have e : (entry i u a : ℝ) * (bot i a : ℝ) = (top i a u : ℝ) := by exact_mod_cast h
  have b₁ : bin (i+1) (a+1) = (i+1).choose (a+1) :=
    (Nat.choose_eq_factorial_div_factorial (by omega)).symm
  have b₂ : bin (2*i+2) (i-a) = (2*i+2).choose (i-a) :=
    (Nat.choose_eq_factorial_div_factorial (by omega)).symm
  have pos : (bot i a : ℝ) ≠ 0 := by
    unfold bot
    rw [b₂]
    exact_mod_cast (Nat.mul_pos (pow_pos (Nat.factorial_pos _) 2)
      (Nat.choose_pos (by omega : i-a ≤ 2*i+2))).ne'
  rw [← eq_div_iff pos] at e
  rw [e]
  simp only [top, bot, b₁, b₂, weight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms entry_eq
end Bolza.Crossing
