import MGSurvey

/-! # A lower bound independent of two cuff displacements

The trace has four positive or zero summands. In each opposite pair
the diagonal factors cancel in the product, leaving a bound from
the geometric mean. -/
namespace Klein.CuffCost
open Box.Spin Box.Tetra Pants Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

private theorem opposite {a b c d u v w z p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (huv : u*v = 1) (hwz : w*z = 1) (hab : a*b = p^2) (hcd : c*d = q^2) :
    2 * (p*q) ≤ a*u*c*w + b*v*d*z := by
  let A := a*u*c*w
  let B := b*v*d*z
  have h : A*B = (p*q)^2 := by
    calc
      _ = (a*b)*(c*d)*(u*v)*(w*z) := by unfold A B; ring
      _ = _ := by rw [hab,hcd,huv,hwz,mul_one,mul_one,mul_pow]
  apply le_of_sq_le_sq _ (show 0 ≤ A+B from by unfold A B; positivity)
  change (2*(p*q))^2 ≤ (A+B)^2
  rw [mul_pow,←h]
  linarith only [sq_nonneg (A-B)]

private theorem factor_nonneg (x : ℝ) (i : Bool) : 0 ≤ diagonal x i i := by
  simp only [diagonal,if_true]
  exact (exp_pos _).le

private theorem factors (x : ℝ) : diagonal x false false * diagonal x true true = 1 := by
  simp only [diagonal,if_true,orientation,Bool.false_eq_true,if_false,←exp_add]
  rw [show -1/2*x + 1/2*x = 0 by ring,exp_zero]

private theorem right_diag (A : Mat) (x : ℝ) (i j : Bool) :
    mul A (diagonal x) i j = A i j * diagonal x j j := by
  cases j <;> simp [mul,diagonal]

theorem sandwich {M N : Mat} {r s : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j)
    (m₁ : M false false * M true true = 1 + M false true * M true false)
    (n₁ : N false false * N true true = 1 + N false true * N true false)
    (m₂ : M false true * M true false = (sinh r)^2)
    (n₂ : N false true * N true false = (sinh s)^2)
    (x y : ℝ) :
    2 * cosh (r + s) ≤ trace (mul (mul (mul M (diagonal x)) N) (diagonal y)) := by
  rw [m₂,←cosh_sq'] at m₁
  rw [n₂,←cosh_sq'] at n₁
  have same := opposite (hM false false) (hM true true) (hN false false) (hN true true)
    (factor_nonneg x false) (factor_nonneg x true) (factor_nonneg y false)
    (factor_nonneg y true) (factors x) (factors y) m₁ n₁
  have across := opposite (hM true false) (hM false true) (hN false true) (hN true false)
    (factor_nonneg x false) (factor_nonneg x true) (factor_nonneg y true)
    (factor_nonneg y false) (factors x) ((mul_comm _ _).trans (factors y))
    ((mul_comm _ _).trans m₂) n₂
  rw [cosh_add,trace,right_diag,right_diag]
  change _ ≤ (mul M (diagonal x) false false * N false false +
    mul M (diagonal x) false true * N true false) * diagonal y false false +
    (mul M (diagonal x) true false * N false true +
    mul M (diagonal x) true true * N true true) * diagonal y true true
  simp only [right_diag]
  linarith only [same,across]

#print axioms sandwich
end
end Klein.CuffCost
