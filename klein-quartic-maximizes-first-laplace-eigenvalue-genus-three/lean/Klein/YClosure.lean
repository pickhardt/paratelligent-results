import YCore
import YTrace

/-! # Vector energy on the closure of the smooth jets -/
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

variable {u : UpperUniformization} {g : ℝ} {s : ScalarInputs u g}
namespace WeakJet.CoreData
variable (a : CoreData s)

theorem div_grad (n : ℕ) : div (a.grad n) =
    (-s.spectrum.scalar.eigen n) • s.spectrum.cutBasis n := by
  apply Lp.ext
  filter_upwards [div_ae (a.grad n),a.grad_ae n,
    Lp.coeFn_smul (-s.spectrum.scalar.eigen n) (s.spectrum.cutBasis n),
    s.spectrum.on_faces n] with x c d e f
  rw [c,d,e,Pi.smul_apply,f,smul_eq_mul]
  exact center_trace s n x

def energy : VectorEnergy s where
  V := a.Domain
  complete := a.tests.isClosed_topologicalClosure.completeSpace_coe
  D := D.comp a.Domain.subtypeL
  div v := div v
  curl v := curl v
  X v := X v
  Y v := Y v
  grad := a.grad
  energy := a.bochner.bilinear
  weitzenbock := a.weitzenbock
  laplace := a.div_grad
  closed := a.curl_grad
  adjoint := a.weak_adjoint

#print axioms energy
end WeakJet.CoreData
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
