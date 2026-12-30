import ProjSector
import ProjDirect
import ProjPartition
import ProjFrameChoice
import NineteenOrtho

/-! # The gradient fields in the Bolza comparison

The scalar gluing formulas supply the symmetry law. Local scalar germs
identify the gradients on the reference sector and bound their changes.
Only the three weight fields require separate approximation data. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Metric Mirrors Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
open scoped InnerProductSpace

structure WeightData (q : Realization ν p charts) (b : MirrorGerm p q.orbit.mirrors) where
  raw : Weights ν
  field : Weights ν
  base : SectorWeights q raw
  old : WeightLaw b raw
  updated : WeightLaw b field
  close : ∀ i, ‖field i - raw i‖ ≤ allowance.q

namespace Patches
variable (a : Patches q) (c : Tube.Centered p) (b : MirrorGerm p q.orbit.mirrors)
  (s : SectorScalars q) (l : SixDisks q) (w : WeightData q b)

def corrected (v : Weights ν) : Raw (area ν) := ⟨a.firstT c b.iso,a.gluedE,v⟩

theorem near : (a.raw w.raw).Near (a.corrected c b w.field) :=
  ⟨a.projected c b.iso, a.auxiliary c,w.close⟩

include l in
theorem gram (i j : Fin 3) :
    ⟪a.firstT c b.iso i,a.firstT c b.iso j⟫_ℝ =
      q.res.lam 0 * (if i = j then 1 else 0) := by
  rw [firstT,firstT,q.projectedGradient_inner]
  exact congrArg (q.res.lam 0 * ·) (orthonormal_iff_ite.mp (q.orthonormal c b.iso l.laws.t) i j)

def companions : Companions (q.scalar c b.iso) := by
  have bound := a.bounds b s w.raw w.base w.old
  have close := a.near c b w
  let seed := (a.raw w.raw).seed (a.corrected c b w.field) bound close Cub.actual.norms.2.2.1
  have rawLaw : (a.raw w.raw).Law q.orbit.mirrors := a.raw_covariance b w.raw w.old
  have newLaw : (a.corrected c b w.field).Law q.orbit.mirrors :=
    a.true_covariance b c l.laws w.field w.updated
  have law := (a.raw w.raw).laws _ bound close Cub.actual.norms.2.2.1 rawLaw newLaw
  have e := Cert.allVerified
  rw [Bool.and_eq_true] at e
  exact q.build c b.iso seed law (a.reference s w.raw w.base) e.1 e.2

#print axioms gram
#print axioms near
#print axioms companions
end Patches
end
end Bolza.Quasi.Surface
