import KleinTensors

/-! # Variational solution of the vector equation

The vector norm uses div, curl and twice the mass. With this convention
the integrated Weitzenböck identity is 4 D*D = I for the complex
coefficient D of the trace-free symmetric derivative. Riesz representation
gives a solution for every square-integrable right hand side. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core


abbrev TensorL := Lp ℂ 2 μ

structure Energy (b : HilbertBasis ℕ ℝ Bulk) (levels : ℕ → ℝ) where
  V : Type
  [normed : NormedAddCommGroup V]
  [innerSpace : InnerProductSpace ℝ V]
  [complete : CompleteSpace V]
  D : V →L[ℝ] TensorL
  div : V → Bulk
  curl : V → Bulk
  X : V → Bulk
  Y : V → Bulk
  grad : ℕ → V
  energy : ∀ v w, ⟪v,w⟫ = ⟪div v,div w⟫ + ⟪curl v,curl w⟫ +
    2 * (⟪X v,X w⟫ + ⟪Y v,Y w⟫)
  weitzenbock : ∀ v w, 4 * ⟪D v,D w⟫ = ⟪v,w⟫
  laplace : ∀ n, div (grad n) = (-levels n) • b n
  closed : ∀ n, curl (grad n) = 0
  adjoint : ∀ v n, ⟪X v,X (grad n)⟫ + ⟪Y v,Y (grad n)⟫ = -⟪div v,b n⟫

namespace Energy
attribute [local instance] normed innerSpace complete
variable {b : HilbertBasis ℕ ℝ Bulk} {levels : ℕ → ℝ} (e : Energy b levels)

def solve (m : TensorL) : e.V :=
  (InnerProductSpace.toDual ℝ e.V).symm
    ((4:ℝ) • (innerSL ℝ m).comp e.D)

theorem tested (m : TensorL) (v : e.V) :
    ⟪e.solve m,v⟫ = 4 * ⟪m,e.D v⟫ := by
  change InnerProductSpace.toDual ℝ e.V (e.solve m) v = _
  rw [solve,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem normal (m : TensorL) (v : e.V) :
    ⟪m - e.D (e.solve m),e.D v⟫ = 0 := by
  rw [inner_sub_left]
  linarith only [e.tested m v,e.weitzenbock (e.solve m) v]

theorem gradient_test (m : TensorL) (n : ℕ) :
    4 * ⟪m,e.D (e.grad n)⟫ = -(levels n + 2) * ⟪e.div (e.solve m),b n⟫ := by
  rw [← e.tested,e.energy,e.closed,e.laplace,inner_zero_right,inner_smul_right,e.adjoint]
  ring

theorem incompressible (m : TensorL) (pos : ∀ n, 0 ≤ levels n)
    (h : ∀ n, ⟪m,e.D (e.grad n)⟫ = 0) : e.div (e.solve m) = 0 := by
  apply b.repr.injective
  ext n
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_zero_right,real_inner_comm]
  have r := e.gradient_test m n
  rw [h n,mul_zero] at r
  exact (mul_eq_zero.mp r.symm).resolve_left (neg_ne_zero.mpr (by linarith only [pos n]))

#print axioms normal
#print axioms incompressible
end Energy
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
