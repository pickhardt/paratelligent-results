import NineteenMeasure

/-! # The surface hypotheses for the central interval -/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}

structure Realization (ν : Measure X) [IsProbabilityMeasure ν] (p : X → ℂ → X)
    (charts : ∀ x, Disk.Chart ν (p x)) where
  lengths : PeriodDisk.BolzaSystole p
  res : Resolution (area ν) p
  diagonal : Thermal.DiskTrace ν p res.lam
  orbit : Mirrors.SectorOrbit (area ν) p
  trials : Trials res (area_volume ν) (triangleAtlas ν res lengths orbit charts) orbit.mirrors

namespace Realization
variable {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p)

theorem first : q.res.lam 0 = Tube.firstGap ν p := q.res.first (ν:=ν) rfl

def input (centered : Tube.Centered p) : Lens.Input (withZero q.res.lam) :=
  q.trials.input centered.center (atlasWords ν q.res q.lengths q.orbit charts)

include centered in
theorem cluster : Nonempty (Cluster q.res.lam) :=
  (q.input centered).bands.fullSpectrum
    (q.diagonal.budget q.lengths centered.move centered.center charts) q.res.ordered

include centered in
theorem multiplicity (iso : Isometric p q.orbit.mirrors) :
    (∀ i, q.res.lam i = q.res.lam 0 ↔ i < 3) ∧
    (∀ i, q.res.lam i = q.res.lam 3 ↔ 3 ≤ i ∧ i < 7) :=
  q.trials.multiplicity centered.center (atlasWords ν q.res q.lengths q.orbit charts)
    iso (q.cluster centered).some

include q centered in
theorem tight : |Tube.firstGap ν p - Bolza.center| ≤ 0.000000464 := by
  rw [← q.first]
  exact (q.cluster centered).some.location.1 0 (by decide)

include q centered in
theorem enclosure :
    3.838886 ≤ Tube.firstGap ν p ∧ Tube.firstGap ν p ≤ 3.838889 := by
  have h := abs_le.mp (q.tight centered)
  unfold Bolza.center at h
  constructor <;> linarith only [h.1,h.2]

#print axioms first
#print axioms multiplicity
#print axioms tight
#print axioms enclosure
end Realization
end
end Bolza.Quasi.Surface
