import MBCurvature
/-! # The area and curvature bounds of the uniformized metric

The intermediate metric has the Codazzi coframe. Its Laplacian
is defined by central differences along unit geodesics of this
metric in two orthogonal directions. Integration against its area
density annihilates the Laplacian on the closed surface. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


open Filter Topology Real
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {m : S → ℂ} {a : DiskAtlas μ}

def stencil (u : S → ℝ) (p : Bool → ℝ → S) (x : S) (t : ℝ) :=
  ((u (p false t) - u x) + (u (p false (-t)) - u x) +
   (u (p true t) - u x) + (u (p true (-t)) - u x)) / t^2

structure Uniformizer (d : Differential a m) where
  u : S → ℝ
  continuous : Continuous u
  directions : S → Bool → ℝ → S
  lap : S → ℝ
  trace : ∀ x, Tendsto (stencil u (directions x) x) (𝓝[>] (0:ℝ)) (𝓝 (lap x))
  closed : Integrable (fun x => lap x * (1-‖m x‖^2)) μ ∧
    (∫ x, lap x * (1-‖m x‖^2) ∂μ) = 0
  uniform : ∀ x, (Cartan.curvature (Cartan.A (d.q x)) (Cartan.B (d.q x)) - lap x) /
    exp (u x)^2 = -1

namespace Uniformizer
variable {d : Differential a m} (b : Uniformizer d)
  (sm : ∀ x, ‖m x‖ < 1)

theorem minimum (x : S) (h : ∀ y, b.u x ≤ b.u y) : 0 ≤ b.lap x := by
  apply ge_of_tendsto (b.trace x)
  exact Filter.Eventually.of_forall fun t => div_nonneg (add_nonneg (add_nonneg (add_nonneg
    (sub_nonneg.mpr (h _)) (sub_nonneg.mpr (h _))) (sub_nonneg.mpr (h _))) (sub_nonneg.mpr (h _)))
      (sq_nonneg t)

include sm in
def metric : Metric m where
  u := b.u
  continuous := b.continuous
  lap := b.lap
  curvature x := Cartan.curvature (Cartan.A (d.q x)) (Cartan.B (d.q x))
  transport x := Cartan.transport (d.holomorphic x) (d.origin x) (sm x)
  equation x := by
    have h := (div_eq_iff (by positivity : exp (b.u x)^2 ≠ 0)).mp (b.uniform x)
    linarith only [h]
  minimum := b.minimum

variable [IsFiniteMeasure μ]
theorem volume (area : μ.real Set.univ = 8*π) :
    (∫ x, (b.metric sm).jac x ∂μ) = 8*π := by
  have e (x : S) : (b.metric sm).jac x = b.lap x * (1-‖m x‖^2) + 1 := by
    let g := b.metric sm
    change exp (g.u x)^2 * (1-‖m x‖^2) = g.lap x * (1-‖m x‖^2) + 1
    rw [g.equation,add_mul,g.transport]
    ring
  simp_rw [e]
  rw [integral_add b.closed.1 (integrable_const _),b.closed.2,integral_const,smul_eq_mul,area]
  ring

#print axioms metric
#print axioms volume
end Uniformizer
end
end Klein.Stability.ComplexTest
