import WCirclePolar
import WCircleMeasure

/-! # The unit-ball estimate for the actual projected eigenfunctions

The external spherical mean theorem is stated for a single arbitrary
eigenfunction. The same normalized radial solution serves all three
components. Neither the orthogonality of the projected modes nor the
polar integration law is an input to that theorem. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

/-- The classical hyperbolic spherical mean theorem in centered
Poincaré coordinates. The sign of lap is the nonnegative convention. -/
structure SphericalMean {X : Type} (p : X → ℂ → X) (lam : ℝ) where
  B : ℝ → ℝ
  V : ℝ → ℝ
  initial : B 0 = 1
  zero : V 0 = 0
  db : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt B (V r) r
  dv : ∀ r ∈ Ioc (0:ℝ) 1, HasDerivAt V (-lam * B r - cosh r / sinh r * V r) r
  cv : ContinuousOn V (Icc 0 1)
  mean : ∀ f : X → ℝ, C2 p f → (∀ x, lap p f x = lam * f x) →
    ∀ x r, r ∈ Icc (0:ℝ) 1 → Disk.average (f ∘ p x) (circleSq r) = f x * B r

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Realization ν p charts) (c : Tube.Centered p) (b : MirrorGerm p q.orbit.mirrors)
    (l : SixDisks q) (mean : SphericalMean p (q.res.lam 0))

def trialCircles : MassField.Circles (area ν) (trialPhi q c b) (q.res.lam 0) where
  norm := by
    intro v
    have a := trial_mass_sq q c l b v
    change (∫ x, ((MassField.lin (trialPhi q c b) v) x)^2 ∂area ν) = First.sq v
    simpa only [MassField.lin,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      trialPhi,ContinuousMap.coe_mk,trialValue,Fin.sum_univ_three] using a
  σ := fun x r => roundMeasure (p x) (circleSq r)
  prob := fun x r _ => round_probability _ _ (charts x).meas
  region := circleRegion p
  polar := by
    intro x f
    simp_rw [round_average _ _ (charts x).meas f.continuous.measurable]
    exact chart_polar q.lengths x (charts x) f
  b := mean.B
  v := mean.V
  initial := mean.initial
  zero := mean.zero
  db := mean.db
  dv := mean.dv
  cv := mean.cv
  means := by
    intro x i r hr
    rw [round_average _ _ (charts x).meas (trialPhi q c b i).continuous.measurable]
    exact mean.mean _ (q.firstRep_smooth c b.iso i) (q.firstRep_lap c b.iso i) x r hr

#print axioms trialCircles
end
end Bolza.Quasi.Surface
