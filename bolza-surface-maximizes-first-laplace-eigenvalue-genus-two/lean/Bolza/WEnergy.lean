import WLinkedRows
import WCoupling
import WWeighted

/-! # Assembling the corrected energy under the actual chart change -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1250000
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
    (ph : m.phase = Poincare.Center.square c)
local notation "A" => m.auxModes c h s l hl (Marking.w M) ‖y‖
local notation "T" => correctedTests q c b l (Marking.w M) ‖y‖ change target
local notation "U" => fun w x => Deformation.combine (Marking.v M) w (m.row t x) / (‖y‖:ℂ)

def linked : Correct.Linked ((M).metric ht) (T) (A) ((D).coeff hl).β
    (Real.sqrt (First.sq (M).w)) ((D).coeff hl).T := by
  refine ⟨inversion q,U (M).w,U (-(M).w),fun i => grad p (q.firstRep c b.iso i),
    m.corrected_row c h t form s l hl y g ht change target ph,?_,?_,?_,?_,?_⟩
  · intro x
    have nz : (‖y‖:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [mul_div_cancel₀ _ nz]
    rfl
  · simpa only [trialSlope_axis] using trial_base q c h l b
  · exact m.weighted c h t s l hl (M).v (M).w ht (M).size
  · simpa only [trialSlope_axis] using m.trial_trace c h t s l (M).v (M).w ‖y‖
  · rw [Real.sq_sqrt (show 0 ≤ First.sq (M).w by unfold First.sq; positivity)]
    exact m.coupling c h t s l hl (M).v (M).w ht

#print axioms linked
end Quadratics
end
end Bolza.Quasi.Surface
