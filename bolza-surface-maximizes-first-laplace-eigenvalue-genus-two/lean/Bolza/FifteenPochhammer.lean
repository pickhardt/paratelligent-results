import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The summands of the crossing polynomial in Kravchuk–Mazáč–Pal,
Eq. (162), specialized to one-forms and p = i + 2. -/
namespace Bolza.Crossing
noncomputable section

/-- Rising factorial, with the empty product equal to one. -/
def rise (x : ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (x + (k : ℝ))

/-- Coefficient of the Newton product of order a, before summing over b.
In the triangle a + b ≤ i the third index is c = i - a - b. -/
def raw (i a b : ℕ) : ℝ :=
  let p : ℝ := i + 2
  let c := i - a - b
  (-1 : ℝ)^a * rise (2 + (a : ℝ)) c * rise (1-p) b ^ 2 /
    ((Nat.factorial c : ℝ) * rise (2-2*p) b * (Nat.factorial b : ℝ) *
     (Nat.factorial a : ℝ)^2)

theorem rise_nat (n k : ℕ) :
    rise (n : ℝ) k = (n.ascFactorial k : ℝ) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    unfold rise at *
    rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add,
      mul_comm]

theorem rise_neg_nat (n k : ℕ) (h : k ≤ n) :
    rise (-(n : ℝ)) k = (-1 : ℝ)^k * (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le h
    unfold rise at *
    rw [Finset.prod_range_succ, ih hk, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk, pow_succ]
    ring

theorem raw_eq (i a b : ℕ) (ha : a ≤ i) (hb : b ≤ i-a) :
    raw i a b = ((-1:ℝ)^a / (Nat.factorial a : ℝ)^2) *
      ((-1:ℝ)^b * ((i+1-b).choose (a+1) : ℝ) *
      ((i+1).choose b : ℝ)^2 / ((2*i+2).choose b : ℝ)) := by
  have h₁ : b ≤ i+1 := by omega
  have h₂ : b ≤ 2*i+2 := by omega
  have hc : a + 1 + (i-a-b) = i + 1 - b := by omega
  have hpos : rise (2 + (a : ℝ)) (i-a-b) =
      (Nat.factorial (i-a-b) : ℝ) * ((i+1-b).choose (a+1) : ℝ) := by
    rw [show 2 + (a : ℝ) = ((a+1+1 : ℕ) : ℝ) by push_cast; ring, rise_nat,
      Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← Nat.choose_symm_add,
      hc]
  unfold raw
  dsimp only
  rw [hpos, show 1 - ((i : ℝ)+2) = -((i+1 : ℕ) : ℝ) by push_cast; ring,
    show 2 - 2*((i : ℝ)+2) = -((2*i+2 : ℕ) : ℝ) by push_cast; ring,
    rise_neg_nat _ _ h₁, rise_neg_nat _ _ h₂,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul]
  have hf (n : ℕ) : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : ((2*i+2).choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h₂).ne'
  field_simp [hf, hn]
  ring

#print axioms raw_eq
end
end Bolza.Crossing
