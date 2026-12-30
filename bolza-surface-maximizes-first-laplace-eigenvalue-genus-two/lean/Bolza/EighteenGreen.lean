import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Resolvent bounds from the Green identity

Test the shifted equation with its solution. For scalar right-hand sides
and divergences the resulting estimates follow by completing a square.
-/
namespace Bolza.Green
open scoped InnerProductSpace
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

structure Scalar (a u : H) (g : G) : Prop where
  test : ‖g‖^2 + 2*‖u‖^2 = ⟪a,u⟫_ℝ

structure Vector (b : G) (u : H) (g : G) : Prop where
  test : ‖g‖^2 + 2*‖u‖^2 = ⟪b,g⟫_ℝ

variable {a u : H} {b g : G}

omit [InnerProductSpace ℝ G] in
theorem Scalar.gradient (s : Scalar a u g) : ‖g‖ ≤ 0.354 * ‖a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  linarith only [s.test,real_inner_le_norm a u,sq_nonneg (4*‖u‖-‖a‖),sq_nonneg ‖a‖]

omit [InnerProductSpace ℝ G] in
theorem Scalar.contract (s : Scalar a u g) : ‖a - (2:ℝ) • u‖ ≤ ‖a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two]
  rw [← s.test]
  linarith only [sq_nonneg ‖g‖,sq_nonneg ‖u‖]

omit [InnerProductSpace ℝ H] in
theorem Vector.gradient (s : Vector b u g) : ‖g‖ ≤ ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [s.test,real_inner_le_norm b g,sq_nonneg (‖b‖-‖g‖),sq_nonneg ‖u‖]

theorem Vector.value (s : Vector b u g) : ‖(2:ℝ) • u‖ ≤ 0.708 * ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two]
  linarith only [s.test,real_inner_le_norm b g,sq_nonneg (2*‖g‖-‖b‖),sq_nonneg ‖b‖]

#print axioms Scalar.gradient
#print axioms Scalar.contract
#print axioms Vector.gradient
#print axioms Vector.value
end Bolza.Green
