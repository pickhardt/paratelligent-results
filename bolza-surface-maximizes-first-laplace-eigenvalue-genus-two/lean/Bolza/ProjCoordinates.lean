import ProjFields
import ProjLocal
import TwentyAxes
import TwentyMatch

/-! # Restriction of the raw derivatives to the reference triangle

The local inputs concern scalar polynomials and the coordinate change.
Their derivatives are taken inside the proof.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Metric Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}

def SectorScalars (q : Realization ν p charts) : Prop :=
  ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    (∀ i, (fun w => q.trials.t.raw i (p q.orbit.center w)) =ᶠ[𝓝 (Triangle.cpx z)]
      fun w => bareT w i) ∧
    (∀ i, (fun w => q.trials.e.raw i (p q.orbit.center w)) =ᶠ[𝓝 (Triangle.cpx z)]
      fun w => bareE w i)

def Recenter (q : Realization ν p charts) (z r : ℂ) : Prop :=
  ‖r‖ = 1 ∧ ∀ w ∈ ball (0:ℂ) 1,
    p (p q.orbit.center z) (Tube.shift z r w) = p q.orbit.center w

namespace Patches
variable (a : Patches q)

omit [CompactSpace X] in
private theorem restrict_base (q : Realization ν p charts) {P : X → Prop}
    (h : ∀ᵐ x ∂area ν, P x) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, P (p q.orbit.center (Triangle.cpx z)) := by
  have m := Triangle.base_area q.lengths q.orbit.center (charts q.orbit.center)
  exact m.quasiMeasurePreserving.ae (ae_restrict_of_ae h)

theorem local_gradients (h : SectorScalars q) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∀ r : ℂ, Recenter q (Triangle.cpx z) r →
      (∀ i, a.rawT i (p q.orbit.center (Triangle.cpx z)) = star r *
        ((((1-‖Triangle.cpx z‖^2 : ℝ) : ℂ) * Cert.wirtinger (fun w => bareT w i)
          (Triangle.cpx z)) / (Cub.actual.f:ℂ))) ∧
      (∀ i, a.rawE i (p q.orbit.center (Triangle.cpx z)) = star r *
        ((((1-‖Triangle.cpx z‖^2 : ℝ) : ℂ) * Cert.wirtinger (fun w => bareE w i)
          (Triangle.cpx z)) / (Cub.actual.h:ℂ))) := by
  have u := ae_all_iff.mpr (fun i => (a.rawT_ae i).and (q.trials.t.raw_smooth i (a.t i)))
  have v := ae_all_iff.mpr (fun i => (a.rawE_ae i).and (q.trials.e.raw_smooth i (a.e i)))
  filter_upwards [restrict_base q u, restrict_base q v, h, Layout.full_triangle] with z hu hv hz zt
  have small := PeriodDisk.patch_small (Triangle.inside (Set.mem_image_of_mem Triangle.cpx zt))
  intro r hr
  constructor
  · intro i
    exact (hu i).1.trans (centered_component small hr.1 hr.2 (hu i).2 (hz.1 i) _)
  · intro i
    exact (hv i).1.trans (centered_component small hr.1 hr.2 (hv i).2 (hz.2 i) _)

#print axioms local_gradients
end Patches
end
end Bolza.Quasi.Surface
