import WExplicit
import WDirectional

/-! # An anisotropic upper bound for every marked deformation -/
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

def visible : ℝ := Real.sqrt (First.sq (m.imagPart t y))

include c h form s l g ht change target in
theorem directional (size : ‖y‖ ≤ 0.04) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ 3.357*‖y‖^2 - 1.148*m.visible t y := by
  have bounds := q.enclosure c
  rw [← q.first] at bounds ⊢
  have low : 0 ≤ q.res.lam 0 := by linarith only [bounds.1]
  let a := m.marking c h t form s l low y g
  have e : (m.visible t y)^2 = First.sq a.v := by
    have z : a.v = m.imagPart t y := m.marking_im c h t form s l low y g
    rw [z,visible,Real.sq_sqrt]
    unfold First.sq
    positivity
  obtain ⟨f⟩ := firstMode (d:=a.metric ht) (p:=r) ((D).matrix low) a.v a.w e ht size
    (fun u hu => ⟨m.mode c h t form s l low y g ht change target u hu⟩)
  exact f.directional ht.le size (Real.sqrt_nonneg _) low bounds.2
    (((D).coeff low).bounds bounds.1 bounds.2).1

include c h in
theorem visible_pair :
    (m.visible t y)^2 + (m.visible t (Complex.I • y))^2 = ‖y‖^2 := by
  unfold visible
  rw [quarter_turn,Real.sq_sqrt,Real.sq_sqrt,← m.split_norm c h t y] <;>
    unfold First.sq <;> positivity

#print axioms directional
#print axioms visible_pair
end Quadratics
end
end Bolza.Quasi.Surface
