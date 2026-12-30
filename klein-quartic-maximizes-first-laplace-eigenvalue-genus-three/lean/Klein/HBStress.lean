import HBColumn

/-! # Bilinear error on the mirror banks

One integrated product of tangent and normal derivatives is controlled
entrywise by Cauchy–Schwarz. The Frobenius estimate sums the two
indices independently. Apply it to both products in the stress tensor,
then expand the error on subtracting the projected eigenfunction.
-/
namespace Klein.Stability
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Column Finset

structure Product (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  pair : H →ₗ[ℝ] H →ₗ[ℝ] CMat
  row : H → ℕ → ℝ
  col : H → ℕ → ℝ
  rows : ∀ x, ∑ i ∈ range 8, row x i ^ 2 ≤ ‖x‖^2
  cols : ∀ x, ∑ i ∈ range 8, col x i ^ 2 ≤ ‖x‖^2
  cauchy : ∀ x y, ∀ i ∈ range 8, ∀ j ∈ range 8, ‖pair x y i j‖ ≤ row x i * col y j

theorem Product.bound (p : Product H) (x y : H) : frob (p.pair x y) ≤ ‖x‖*‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frob_sq,mul_pow]
  refine le_trans ?_ (mul_le_mul (p.rows x) (p.cols y)
    (sum_nonneg (fun i _ => sq_nonneg _)) (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (p.cauchy x y i hi j hj) 2

theorem squareDiff (p : Product H) (x y : H) :
    frob (p.pair x x - p.pair y y) ≤ 2*‖x‖*‖x-y‖ + ‖x-y‖^2 := by
  have e : p.pair x x - p.pair y y =
      p.pair x (x-y) + p.pair (x-y) y := by
    simp only [map_sub,LinearMap.sub_apply];abel
  rw [e]
  have k := (frob_triangle (p.pair x (x-y)) (p.pair (x-y) y)).trans
    (add_le_add (p.bound x (x-y)) (p.bound (x-y) y))
  have h : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by simpa only [sub_sub_cancel] using norm_sub_le x (x-y)
  apply k.trans
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (x-y))]

variable {c : Calculus H}
structure Mirror (c : Calculus H) where
  tn : Product H
  nt : Product H
  restrict : H →ₗ[ℝ] H
  trace : ∀ x, ‖restrict x‖ ≤ ‖c.q x‖

namespace Mirror
variable (m : Mirror c)

def matrix (x : H) : CMat :=
  m.tn.pair (m.restrict x) (m.restrict x) + m.nt.pair (m.restrict x) (m.restrict x)

theorem diff (f y : H) (a : ‖m.restrict f‖ ≤ 5 * normBudget 1) :
    frob (m.matrix f - m.matrix y) ≤ 4*(5*normBudget 1)*‖c.q (f-y)‖ + 2*‖c.q (f-y)‖^2 := by
  let x := m.restrict f
  let z := m.restrict y
  have e : m.matrix f - m.matrix y =
      (m.tn.pair x x - m.tn.pair z z) + (m.nt.pair x x - m.nt.pair z z) := by
    unfold matrix x z; abel
  have d : ‖x-z‖ ≤ ‖c.q (f-y)‖ := by simpa [x,z] using m.trace (f-y)
  rw [e]
  apply (frob_triangle (m.tn.pair x x - m.tn.pair z z) (m.nt.pair x x - m.nt.pair z z)).trans
  change ‖x‖ ≤ _ at a
  linarith only [squareDiff m.tn x z,squareDiff m.nt x z,
    mul_le_mul a d (norm_nonneg _) ((norm_nonneg _).trans a),
    pow_le_pow_left₀ (norm_nonneg _) d 2]

#print axioms diff
end Mirror
end
end Klein.Stability
