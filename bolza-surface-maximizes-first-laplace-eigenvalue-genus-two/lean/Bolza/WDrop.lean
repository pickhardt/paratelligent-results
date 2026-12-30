import WLarge

/-! # Quantitative stability in the sector detected by the first variation -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))
    (s : SectorScalars q) (l : SixDisks q)
    (hl : 0 ≤ q.res.lam 0) {σ : Measure X} (y : Q)
    (g : ConformalChange (area ν) σ (t.eval y))
    (ht : 0 < ‖y‖) {r : X → ℂ → X}

local notation "M" => m.marking c h t form s l hl y g
local notation "D" => m.samples c h s l

variable [IsProbabilityMeasure σ] (change : Change p r (t.eval y) g.u) (target : Calculus σ r)
    (large : 3.2*‖y‖^2 ≤ Real.sqrt (First.sq (m.marking c h t form s l hl y g).v))

def largeDirections : (D).trials σ r ‖y‖ hl :=
  ⟨area ν,(M).metric ht,(M).v,(M).w,(M).size,
    fun _ u hu => ⟨m.mode c h t form s l hl y g ht change target u hu⟩,
    fun hsmall => (not_lt_of_ge large hsmall).elim⟩

include m c h t form s l hl y g ht large change target in
theorem large_drop (size : ‖y‖ ≤ 0.032845) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.06367*‖y‖^2 := by
  have bounds := q.enclosure c
  rw [← q.first] at bounds ⊢
  exact Samples.drop (m.largeDirections c h t form s l hl y g ht change target large)
    ht size bounds.1 bounds.2

include m c h t form s l hl y g ht large change target in
theorem large_full (size : ‖y‖ ≤ 0.04) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.04168*‖y‖^2 := by
  have bounds := q.enclosure c
  rw [← q.first] at bounds ⊢
  exact Samples.full (m.largeDirections c h t form s l hl y g ht change target large)
    ht size bounds.1 bounds.2

#print axioms large_drop
#print axioms large_full
end Quadratics
end
end Bolza.Quasi.Surface
