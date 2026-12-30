import HBSpectral

/-! # The projected finite column

The Euclidean derivative budgets give square-density bounds after
conversion to the hyperbolic metric. The factor five follows from
the area and the lower bound two for the conformal length factor.
-/
namespace Klein.Stability
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Column
variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : ℝ} {c : Calculus H}

theorem budget_nonneg (d : ℕ) : 0 ≤ normBudget d := by
  unfold normBudget
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  unfold rate magnitude
  positivity

/-- The squared norm density is bounded by the sum of the two squared
partials after metric contraction. The same estimate, with a weaker
constant, applies to the four Hessian entries. -/
structure Density (μ : Measure S) (t x : ℝ) where
  value : S → ℝ
  integrable : Integrable value μ
  norm : x^2 = ∫ y, value y ∂μ
  pointwise : ∀ᵐ y ∂μ, 2*value y ≤ t^2

theorem Density.bound {t x : ℝ} (d : Density μ t x) (h : 0 ≤ t)
    (area : μ.real Set.univ = 8*π) : x ≤ 5*t := by
  have p : ∀ᵐ y ∂μ, d.value y ≤ t^2/2 := by
    filter_upwards [d.pointwise] with y hy; linarith only [hy]
  have u := integral_mono_ae d.integrable (integrable_const _) p
  rw [integral_const,smul_eq_mul,← d.norm,area] at u
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [u,mul_le_mul_of_nonneg_right (show 8*π ≤ 50 by linarith only [pi_lt_four])
    (sq_nonneg t)]

structure Model (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c : Calculus H) (g : ℝ) where
  s : Operators c g
  f : H
  mean : s.constant (c.u f) = 0
  J : ℝ
  surface : SurfaceIntegrals μ ν ‖c.u f‖ ‖c.shifted f‖ J
  jumps : ‖c.normal f‖ ≤ J ∧ ‖c.jump f‖ ≤ J
  grad : Density μ (normBudget 1) ‖c.d f‖
  hess : Density μ (normBudget 2 + 2*normBudget 1) ‖c.dd f‖

namespace Model
variable (m : Model μ ν c g)
def col : FixedColumn μ ν g where
  spectrum := m.s.window
  F := ‖c.u m.f‖
  Y := c.tile (m.s.Y m.f)
  W := c.tile (m.s.W m.f)
  E := c.tile (m.s.E m.f)
  R := ‖c.shifted m.f‖
  J := m.J
  r0 := norm_nonneg _
  j0 := (norm_nonneg _).trans m.jumps.1
  surface := m.surface
  pythagoras := m.s.pythagoras m.f
  firstEnergy := m.s.firstEnergy m.f
  firstBochner := m.s.firstBochner m.f
  poincare := (m.s.complementary m.f m.mean).2.2
  inverseEnergy := m.s.inverseEnergy m.f m.mean
  inverseBochner := m.s.inverseBochner m.f m.mean
  greenError := m.s.errorGreen m.f m.mean m.jumps.1 m.jumps.2
  greenFirst := m.s.firstGreen m.f m.jumps.1 m.jumps.2
  gradient := by
    change ‖c.d (m.s.E m.f)‖ ≤ 5*normBudget 1 + ‖c.d (m.s.Y m.f)‖
    rw [Operators.E,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right
      (m.grad.bound (budget_nonneg _) m.surface.area) _)
  hessian := by
    change ‖c.dd (m.s.E m.f)‖ ≤ 5*(normBudget 2 + 2*normBudget 1) + ‖c.dd (m.s.Y m.f)‖
    rw [Operators.E,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right
      (m.hess.bound (add_nonneg (budget_nonneg _) (mul_nonneg (by norm_num)
        (budget_nonneg _))) m.surface.area) _)
  broken := m.s.broken m.f m.jumps.1 m.jumps.2

#print axioms col
end Model
end
end Klein.Stability
