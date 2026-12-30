import GSPolynomials

/-! # Verification of the extraction basis

The crossing polynomials have the binomial expansion in `extraction`
below. The common denominator of the **summands** is eight times that of
the **polynomials**. Every integer division in the calculation of the
summands is checked for exactness before using it over the reals. -/
namespace Klein.Moments
open Finset Quad
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 64000

def term (i a b : ℕ) : ℝ :=
  (-1:ℝ)^(a+b) * (Nat.choose (1+a+(i-a-b)) (i-a-b) : ℝ) *
      (Nat.choose (i+1) b : ℝ)^2 /
      ((Nat.choose (2*i+2) b : ℝ) * (a.factorial:ℝ)^2)

def extraction (i : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ range (i+1), (∑ b ∈ range (i-a+1), term i a b) *
    ∏ k ∈ range a, (x + (k:ℝ)*(k+1))

namespace Basis
private def bin (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)
private def common : ℤ := 8*denominator
private def den (i a b : ℕ) : ℤ := (bin (2*i+2) b : ℤ) * (a.factorial:ℤ)^2
private def entry (i a b : ℕ) : ℤ :=
  (-1:ℤ)^(a+b) * (bin (1+a+(i-a-b)) (i-a-b) : ℤ) *
    (bin (i+1) b : ℤ)^2 * (common / den i a b)
private def weight (i a : ℕ) : ℕ → ℤ
  | 0 => 0
  | b+1 => weight i a b + entry i a b
private def base : ℕ → Poly
  | 0 => [1]
  | k+1 => mul [k*(k+1),1] (base k)
private def row (i : ℕ) : ℕ → Poly
  | 0 => List.replicate 21 0
  | a+1 => plus (row i a) (sc (weight i a (i-a+1)) (base a))

private theorem exact_all : ∀ i : Fin 20, ∀ a : Fin (i.val+1), ∀ b : Fin (i.val-a.val+1),
    (common / den i a b) * den i a b = common := by decide +kernel

private theorem rows : ∀ i : Fin 20, row i (i.val+1) = sc 8 (coefficients i) := by
  decide +kernel

private theorem eq_bin {n k : ℕ} (hk : k ≤ n) : bin n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial hk).symm

private theorem entry_eq {i a b : ℕ} (hi : i < 20) (ha : a ≤ i) (hb : b ≤ i-a) :
    (entry i a b : ℝ) = (common:ℝ) * term i a b := by
  have e : common / den i a b * den i a b = common :=
    exact_all ⟨i,hi⟩ ⟨a,by dsimp; omega⟩ ⟨b,by dsimp; omega⟩
  have nd : den i a b ≠ 0 := by
    unfold den
    rw [eq_bin (show b ≤ 2*i+2 by omega)]
    have h₁ := Nat.choose_pos (show b ≤ 2*i+2 by omega)
    have h₂ := Nat.factorial_pos a
    positivity
  have quot : ((common / den i a b : ℤ) : ℝ) = (common:ℝ)/(den i a b:ℝ) := by
    rw [eq_div_iff (by exact_mod_cast nd : (den i a b:ℝ) ≠ 0), ← Int.cast_mul, e]
  rw [entry,Int.cast_mul,quot,den,term,eq_bin (show i-a-b ≤ 1+a+(i-a-b) by omega),
    eq_bin (show b ≤ i+1 by omega),eq_bin (show b ≤ 2*i+2 by omega)]
  push_cast
  ring

private theorem weight_eq {i a : ℕ} (hi : i < 20) (ha : a ≤ i) (b : ℕ) (hb : b ≤ i-a+1) :
    (weight i a b : ℝ) = (common:ℝ) * ∑ j ∈ range b, term i a j := by
  induction b with
  | zero => simp [weight]
  | succ b ih =>
    rw [weight, Int.cast_add, ih (by omega), entry_eq hi ha (by omega), sum_range_succ, mul_add]

private theorem base_eq (a : ℕ) (x : ℝ) :
    ev (base a) x = ∏ k ∈ range a, (x+(k:ℝ)*(k+1)) := by
  induction a with
  | zero => simp [base,ev]
  | succ a ih =>
    rw [base,evalMul,ih,prod_range_succ]
    simp only [ev]
    push_cast
    ring

private theorem zero_eq (n : ℕ) (x : ℝ) : ev (List.replicate n 0) x = 0 := by
  induction n <;> simp_all [List.replicate_succ,ev]

private theorem row_eq {i : ℕ} (hi : i < 20) (m : ℕ) (hm : m ≤ i+1) (x : ℝ) :
    ev (row i m) x = (common:ℝ) *
      ∑ a ∈ range m, (∑ b ∈ range (i-a+1), term i a b) *
        ∏ k ∈ range a, (x + (k:ℝ)*(k+1)) := by
  induction m with
  | zero => rw [row,zero_eq,sum_range_zero,mul_zero]
  | succ m ih =>
    rw [row,evalPlus,evalSc,base_eq,ih (by omega),
      weight_eq hi (by omega) _ le_rfl,sum_range_succ _ m,mul_add,mul_assoc]

theorem extraction_eq {i : ℕ} (hi : i < 20) (x : ℝ) : extraction i x = F i x := by
  have e : ev (row i (i+1)) x = (common:ℝ) * extraction i x := row_eq hi _ le_rfl x
  have h : row i (i+1) = sc 8 (coefficients i) := rows ⟨i,hi⟩
  rw [h,evalSc,common,Int.cast_mul] at e
  rw [F,eq_div_iff (by norm_num [denominator] : (denominator:ℝ) ≠ 0)]
  apply mul_left_cancel₀ (by norm_num : (8:ℝ) ≠ 0)
  push_cast at e
  rw [e]
  ring

#print axioms extraction_eq
end Basis
end
end Klein.Moments
