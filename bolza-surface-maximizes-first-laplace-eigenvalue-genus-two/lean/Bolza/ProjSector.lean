import ProjCoordinates
import ProjSymmetry
import MomentBounds
import MomentDecision
import MomentSurface

/-! # From the scalar reference formulas to the component estimates

The raw Beltrami triple is separate from the projected one. Only
the raw triple enters the two Dirichlet traces and the density estimate.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Metric Mirrors Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}

/-- The raw quadratic differentials have weight two for the coordinate
rotation that sends the disk point to zero. -/
def SectorWeights (q : Realization ν p charts) (w : Weights ν) : Prop :=
  ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∃ r : ℂ, Recenter q (Triangle.cpx z) r ∧
    ∀ i, w i (p q.orbit.center (Triangle.cpx z)) =
      r^2 * (Cert.beltrami (Triangle.cpx z) i.val / (Cub.actual.q : ℂ))

namespace Patches
variable (a : Patches q) (b : MirrorGerm p q.orbit.mirrors)

def raw (w : Weights ν) : Raw (area ν) := ⟨a.rawT,a.rawE,w⟩

theorem reference (s : SectorScalars q) (w : Weights ν) (h : SectorWeights q w) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      ((a.raw w).localAt (p q.orbit.center (Triangle.cpx z))).Align
        (Moment.disk Cub.actual (Triangle.cpx z)) := by
  filter_upwards [a.local_gradients s,h] with z e k
  obtain ⟨r,hr,hq⟩ := k
  obtain ⟨u,v⟩ := e r hr
  refine ⟨star r,(norm_star _).trans hr.1,?_⟩
  simp only [Raw.localAt,raw,Fiber.change,Moment.disk,star_star,Fiber.mk.injEq]
  exact ⟨funext u,funext v,funext hq⟩

theorem bounds (s : SectorScalars q) (w : Weights ν) (h : SectorWeights q w)
    (hw : WeightLaw b w) : (a.raw w).Bounds := by
  let t := triangleAtlas ν q.res q.lengths q.orbit charts
  have k : Initial t (a.raw w) := by
    filter_upwards [a.reference s w h] with z hz
    change ((a.raw w).localAt (q.orbit.mirrors.act (q.orbit.word 0)
      (p q.orbit.center (Triangle.cpx z)))).Align _
    rw [q.local_value z]
    exact hz
  have l : (a.raw w).Law q.orbit.mirrors := a.raw_covariance b w hw
  have c := Cert.allVerified
  rw [Bool.and_eq_true] at c
  exact all_bounds t (a.raw w) q.reaches l k c.1 Cub.actual.beltrami
    Cub.actual.norms.1.1 Cub.actual.norms.2.1.1 Cub.I1.2 Cub.I4.2

#print axioms reference
#print axioms bounds
end Patches
end
end Bolza.Quasi.Surface
