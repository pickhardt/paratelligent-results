import WGreen

/-! # Assembling the mass and energy of the corrected trial -/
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
variable (mean : SphericalMean p (q.res.lam 0)) (R : Resolvent q)
    (data : m.Curvature c h t form s l hl y g ht R)

def massTrial : MassData (area ν) ‖y‖ (Real.sqrt (First.sq (M).v) / ‖y‖^2)
    (Real.sqrt (First.sq (M).w) / ‖y‖) (q.res.lam 0) ((D).coeff hl).W where
  J := inversionMap c b
  inv := inversion_mp q
  φ := trialPhi q c b
  ψ := trialPsi q (M).w ‖y‖
  anti := first_inversion c b l
  fixed := by
    intro i x
    change ‖y‖ * auxRow q (M).w ‖y‖ i (inversion q x) = ‖y‖ * auxRow q (M).w ‖y‖ i x
    rw [auxRow_inversion c l (b:=b)]
  circles := trialCircles q c b l mean
  m := m.densityChange c t form y g
  m₂ := m.second c t form y R
  r := m.rest c t form y g R
  residual := by unfold rest; abel
  sys := data.sys
  even := data.even
  odd := data.odd
  full := data.full
  F := m.meanSquare c t form
  K := R.apply (MassField.sq (trialPhi q c b))
  positive := R.positive _ (MassField.sq_nonneg' _)
  preserve := (R.mass _).trans (trialCircles q c b l mean).unit
  response := m.resolvent_pair c l h t form R y
  coefficient := m.response c h t s l hl _ _ (fun _ _ => rfl) (fun _ => rfl)

variable [IsProbabilityMeasure σ] (change : Change p r (t.eval y) g.u) (target : Calculus σ r)
    (ph : m.phase = Poincare.Center.square c)

def correctedTrial :
    Corrected ((M).metric ht) r ((D).coeff hl) (Real.sqrt (First.sq (M).v))
      (Real.sqrt (First.sq (M).w)) where
  z := Real.sqrt (First.sq (M).v) / ‖y‖^2
  w := Real.sqrt (First.sq (M).w) / ‖y‖
  B := auxB c l (M).w ‖y‖
  cost := m.auxCost c h s l hl (M).w ‖y‖
  scaleX := (div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')).symm
  nonneg := div_nonneg (Real.sqrt_nonneg _) ht.le
  tests := correctedTests q c b l (M).w ‖y‖ change target
  modes := m.auxModes c h s l hl (M).w ‖y‖
  energy := m.linked c h t form s l hl y g ht change target ph
  mass := m.massTrial c h t form s l hl y g ht mean R data
  smooth := m.gamma_cont c h t form s l hl y g ht
  gammaNorm := data.gammaNorm
  symmetry := rfl
  values := m.trial_values c h s l hl (M).w ‖y‖
  volume := by
    intro x
    rw [m.marking_value c h t form s l hl y g ht]
    rfl
  functions := trial_functions q c b l (M).w ‖y‖ change target

include mean R data ph change target in
theorem correction : m.HasCorrection c h t form s l hl y g ht (r:=r) := by
  refine ⟨m.correctedTrial c h t form s l hl y g ht mean R data change target ph,
    fun _ => rfl,fun _ => rfl,?_⟩
  exact (div_mul_cancel₀ _ ht.ne').symm

#print axioms massTrial
#print axioms correctedTrial
#print axioms correction
end Quadratics
end
end Bolza.Quasi.Surface
