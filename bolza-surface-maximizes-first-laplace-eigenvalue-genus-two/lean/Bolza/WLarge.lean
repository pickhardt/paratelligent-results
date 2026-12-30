import WChange
import WCompression

/-! # Realizing the large-sector test family on the marked surface -/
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

theorem marking_value (x : X) :
    ((M).metric ht).bel x = t.eval y x :=
  ((m.coordinates c h t y).choose_spec.choose_spec.2 x).symm

variable [IsProbabilityMeasure σ] (change : Change p r (t.eval y) g.u) (target : Calculus σ r)

def mode (u : First.V) (hu : First.sq u = 1) :
    Mode ((M).metric ht) r (q.res.lam 0) (((D).matrix hl).eval (M).v (M).w u) := by
  have h₂ := trial_c2 q c b u
  have k := m.compression c h t s l hl u (M).v (M).w
  refine ⟨change.test q.res.calculus target h₂ (trial_mean q c b u),
    trial_mass q c l b u hu,trialSlope q c b u,change.transformed (trialValue q c b u),
    ?_,?_,continuous_int (trial_dir_continuous q c b u),k.1,trial_energy q c h l b u hu,k.2⟩
  · apply ae_of_all
    intro x
    rw [← trial_grad q c b u, m.marking_value c h t form s l hl y g ht]
    exact change.covector h₂ x
  · exact ae_of_all _ (change.scale _)

#print axioms marking_value
#print axioms mode
end Quadratics
end
end Bolza.Quasi.Surface
