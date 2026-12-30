import WJWeight
import WJChain
import WJScalar
import WRowMirror
import WTests
import WRowInt
import WCorrection

/-! # Pairing the corrected rows under inversion -/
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

include c b l in
theorem auxRow_inversion (w : First.V) (z : ℝ) (i : Fin 3) (x : X) :
    auxRow q w z i (inversion q x) = auxRow q w z i x := by
  simp only [auxRow,aux_inversion c b l]

def corrected_row (i : Fin 3) :
    Correct.Row ((M).metric ht) ((T) i) (inversion q) (U (M).w) (U (-(M).w))
      (grad p (q.firstRep c b.iso i)) ((A).b i) := by
  have E := m.row_integrable c h t s l hl (M).v (M).w ‖y‖ i
  refine ⟨?_,?_,E.ia,E.ib,E.iw,E.iv,E.ic⟩
  · intro x
    refine ⟨-inversionPhase q b x, by rw [norm_neg,inversionPhase_unit],
      reflected q b (m.row_mirror c h t form ph) x (M).v (M).w ‖y‖,?_,?_⟩
    · rw [neg_mul]
      exact anti_gradient q b (q.firstRep_smooth c b.iso i) (first_inversion c b l i) x
    · rw [← m.trial_aux_grad c h s l hl (M).w ‖y‖,← m.trial_aux_grad c h s l hl (M).w ‖y‖,
        neg_mul,neg_neg]
      exact fixed_gradient q b (auxRow_c2 q (M).w ‖y‖ i)
        (auxRow_inversion c l (b:=b) (M).w ‖y‖ i) x
  · intro x
    have pull := m.trial_pull c h s l hl (M).w ‖y‖ change target i x
    rw [trialSlope_axis] at pull
    rw [m.marking_value c h t form s l hl y g ht]
    exact pull

#print axioms corrected_row
end Quadratics
end
end Bolza.Quasi.Surface
