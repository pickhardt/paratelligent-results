import YClosure
import YIndex
import YSplit

/-! # The comparison from vector test data
The only size constraint here concerns the entire orthogonal complement
of the strain operator. The twelve canonical seeds identify that space.
No equation for the vector field of the twist is presupposed. -/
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

open Gauge
namespace WeakJet
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

structure Foundation where
  core : CoreData s
  finite : FiniteDimensional ℝ (obstruction core.energy)
  dimension : Module.finrank ℝ (obstruction core.energy) ≤ 12
  smooth : (Faces → Gauge.Jet) → Prop
  component : ∀ z, (generator s).seed.frame.vectors.smooth z →
    ∀ i, smooth (s.analysis.tiling.jet z i)
  star : ∀ {f}, smooth f → smooth (fun x => (f x).star)
  green : ∀ (v : core.Domain) {f k}, smooth f → smooth k →
    Vanishes μ (fun x => Gauge.green (read v x) (f x) (k x))
  grad : ∀ (v : core.Domain) {f k}, smooth f → smooth k → Vanishes μ (fun x =>
    driftGrad (read v x) (f x) (k x) + divW (read v x) * ((f x).u * (k x).u + (f x).v * (k x).v))
  val : ∀ (v : core.Domain) {f k}, smooth f → smooth k → Vanishes μ (fun x =>
    driftVal (read v x) (f x) (k x) + divW (read v x) * ((f x).f * (k x).f))
  tensor : ∀ v : core.Domain, TensorLaw (generator s).seed.disks (read v)

namespace Foundation
variable {s} (a : Foundation s)

def laws : VectorLaws s where
  energy := a.core.energy
  J v := read (a.core.Domain.subtypeL v)
  coeff v := D_ae (a.core.Domain.subtypeL v)
  trace v := div_ae (a.core.Domain.subtypeL v)
  hessian := a.core.strain_grad
  weakKernel := index_kernel s a.core.energy (fun v => read (a.core.Domain.subtypeL v))
    (fun v => D_ae (a.core.Domain.subtypeL v)) a.tensor a.finite a.dimension
  smooth := a.smooth
  component := a.component
  star := a.star
  green := a.green
  grad := a.grad
  val := a.val
  tensor := a.tensor

def reference : Source g := a.laws.source

#print axioms laws
#print axioms reference
end Foundation
end WeakJet
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
