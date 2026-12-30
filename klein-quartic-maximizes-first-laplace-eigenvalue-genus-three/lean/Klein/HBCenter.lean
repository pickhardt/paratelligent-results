import HBResponse

/-! # A single reference surface for the two signed tests

The same trial column, eigenprojection, twist and group action are
used on the two summands. The formulas for the discretized analytic
tests and the true mirror variation enter before the perturbation.
All five traces and norms used below refer to the same fields.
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

structure Scene (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c : Calculus H) (g : ℝ) where
  model : Model μ ν c g
  mirrors : Mirror c
  symmetry : Symmetry H
  bankMeasure : Measure B
  finite : IsFiniteMeasure bankMeasure
  length : bankMeasure.real Set.univ ≤ 36
  derivative : Density bankMeasure (normBudget 1) ‖mirrors.restrict model.f‖
  analytic : ∀ b, fixedClassModel.exactMatrix b =
    filtered symmetry.U b (mirrors.matrix model.f)
  stress : mirrors.matrix (model.s.Y model.f) =
    symmetry.L symmetry.twist.vector + symmetry.L symmetry.twist.vector

namespace Scene
variable (s : Scene μ ν c g)

def response := s.symmetry.response

theorem bank :
    ‖s.mirrors.restrict s.model.f‖ ≤ 5 * normBudget 1 := by
  letI := s.finite
  have p : ∀ᵐ y ∂s.bankMeasure, s.derivative.value y ≤ (normBudget 1)^2 / 2 := by
    filter_upwards [s.derivative.pointwise] with y hy
    linarith only [hy]
  have u := integral_mono_ae s.derivative.integrable (integrable_const _) p
  rw [integral_const,smul_eq_mul,← s.derivative.norm] at u
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (budget_nonneg _))
  linarith only [u,mul_le_mul_of_nonneg_right s.length (sq_nonneg (normBudget 1)),
    sq_nonneg (normBudget 1)]

def certified (b : Bool) :
    CertifiedClass s.model.col.column.localColumn fixedClassModel b where
  scale := |s.response.scale b|
  twist := ‖s.response.twist.vector‖
  part := ‖s.response.part b‖
  collar := collarFactor
  mirror := 2 * |s.response.scale b| * ‖s.response.part b‖
  error := frob (s.mirrors.matrix s.model.f - (s.response.total + s.response.total))
  nonneg := abs_nonneg _
  orthogonal := s.response.part_le b
  constantMode := s.response.twist.size
  collarLower := collar_lower
  expansion := by
    rw [response,s.symmetry.total,← s.stress]
    exact s.mirrors.diff s.model.f (s.model.s.Y s.model.f) s.bank
  perturbation := by
    rw [s.analytic b]
    exact s.response.perturb b _
  banks := rfl

def center : Center μ ν g where
  col := s.model.col
  plus := s.certified true
  minus := s.certified false
end Scene

/-- A Hilbert realization of the common reference data. -/
structure Reference (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : ℝ) where
  space : Type
  [normed : NormedAddCommGroup space]
  [inner : InnerProductSpace ℝ space]
  calculus : Calculus space
  scene : Scene μ ν calculus g

def Reference.center (a : Reference μ ν g) : Center μ ν g := by
  letI := a.normed
  letI := a.inner
  exact a.scene.center

#print axioms Column.fixedClassModel
#print axioms Center
#print axioms Scene.certified
#print axioms Reference.center
end
end Klein.Stability
