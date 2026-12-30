import GSExtraction

/-! # Finite block calculation for the first twenty coefficients

In §3.9 of Kravchuk, Mazáč and Pal, specialize to n = 1 and write
p = i+2. The coefficient of z^(m+2) in the discrete block of weight
i+2 is `discrete m i`, for i ≤ m. In the crossed block it is
`crossed m λ`, using Δ(1-Δ) = λ. The following check of the triangular
system is independent of the contour projection in (3.101).
-/
namespace Klein.KMP
open Moments Quad Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def discrete (m i : ℕ) : ℝ :=
  (Nat.choose (m+1) (m-i) : ℝ)^2 / (Nat.choose (m+i+3) (m-i) : ℝ)

def crossed (m : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ range (m+1),
    (-1:ℝ)^a * (Nat.choose (m+1) (m-a):ℝ) / (a.factorial:ℝ)^2 *
      ∏ k ∈ range a, (x + (k:ℝ)*(k+1))

@[simp] theorem discrete_self (i : ℕ) : discrete i i = 1 := by simp [discrete]

namespace Check
private def bin (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)
private def D := Moments.denominator
private def d (m i : ℕ) : ℤ := bin (m+i+3) (m-i)
private def f (i : ℕ) : ℤ := (i.factorial:ℤ)^2
private def l (m i : ℕ) : ℤ := (bin (m+1) (m-i):ℤ)^2 * (D / d m i)
private def r (m i : ℕ) : ℤ := (-1)^i * (bin (m+1) (m-i):ℤ) * (D / f i)
private def base : ℕ → Poly
  | 0 => [1]
  | k+1 => mul [k*(k+1),1] (base k)
private def acc (g : ℕ → Poly) : ℕ → Poly
  | 0 => List.replicate 21 0
  | k+1 => plus (acc g k) (g k)

private theorem exact_all : ∀ m : Fin 20, ∀ i : Fin (m.val+1),
    (D / d m i) * d m i = D ∧ (D / f i)*f i = D := by decide +kernel
private theorem rows : ∀ m : Fin 20,
    acc (fun i => sc (l m i) (coefficients i)) (m.val+1) =
      sc D (acc (fun i => sc (r m i) (base i)) (m.val+1)) := by decide +kernel

private theorem eq_bin {n k : ℕ} (hk : k ≤ n) : bin n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial hk).symm

private theorem eq_div {z : ℤ} (h : D / z * z = D) :
    ((D / z : ℤ) : ℝ) = (D:ℝ)/(z:ℝ) := by
  have nz : z ≠ 0 := by rintro rfl; norm_num [D,Moments.denominator] at h
  rw [eq_div_iff (by exact_mod_cast nz : (z:ℝ) ≠ 0),← Int.cast_mul,h]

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
private theorem acc_eq (g : ℕ → Poly) (n : ℕ) (x : ℝ) :
    ev (acc g n) x = ∑ i ∈ range n, ev (g i) x := by
  induction n with
  | zero => rw [acc,zero_eq,sum_range_zero]
  | succ n ih => rw [acc,evalPlus,ih,sum_range_succ]

theorem triangular {m : ℕ} (hm : m < 20) (x : ℝ) :
    crossed m x = ∑ i ∈ range (m+1), discrete m i * extraction i x := by
  have e : acc (fun i => sc (l m i) (coefficients i)) (m+1) =
      sc D (acc (fun i => sc (r m i) (base i)) (m+1)) := rows ⟨m,hm⟩
  have h := congrArg (fun p => ev p x) e
  simp only [evalSc,acc_eq,base_eq] at h
  have nd : (D:ℝ) ≠ 0 := by norm_num [D,Moments.denominator]
  apply mul_left_cancel₀ (mul_ne_zero nd nd)
  rw [crossed,mul_assoc]
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have z := (exact_all ⟨m,hm⟩ ⟨i,mem_range.mp hi⟩).2
    change D / f i * f i = D at z
    rw [r,Int.cast_mul,eq_div z,f,eq_bin (show m-i ≤ m+1 by omega)]
    push_cast
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have j := mem_range.mp hi
    have z := (exact_all ⟨m,hm⟩ ⟨i,j⟩).1
    change D / d m i * d m i = D at z
    rw [Basis.extraction_eq (by omega),F,discrete,l,Int.cast_mul,eq_div z,
      d,eq_bin (show m-i ≤ m+1 by omega),eq_bin (show m-i ≤ m+i+3 by omega)]
    push_cast
    change _ = _ * (_ * (ev (coefficients i) x / (D:ℝ)))
    rw [mul_assoc (D:ℝ) (D:ℝ) _, mul_left_comm (D:ℝ) _ (ev (coefficients i) x / (D:ℝ)),
      mul_div_cancel₀ _ nd]
    ring

#print axioms triangular
end Check
end
end Klein.KMP
