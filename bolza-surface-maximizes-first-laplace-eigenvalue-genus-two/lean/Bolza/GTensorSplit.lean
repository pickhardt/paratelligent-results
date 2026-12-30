import GTensorEstimate
import GTensorPhase
import GSplit
import GSym

/-! # Estimates for the perturbation on the marked surface

The coefficient in the original frame is obtained from the one over
the inverted point by conjugation and the square of the inversion phase.
This restores the pair of coefficients needed in the even-part estimate.
-/
namespace Bolza.Quasi.Surface.Quadratics
open MeasureTheory Deformation Green
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 19000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))
    (s : SectorScalars q) (l : SixDisks q)
    (hl : 0 ≤ q.res.lam 0) {σ : Measure X} (y : Q)
    (g : ConformalChange (area ν) σ (t.eval y)) (ph : m.phase = Poincare.Center.square c)
    (ht : 0 < ‖y‖) (hT : ‖y‖ ≤ 0.04)

local notation "M" => m.marking c h t form s l hl y g

include ph in
theorem tensor_bounds (du : Lp ℂ 2 (area ν)) :
    let B := Tensor.field (area ν) ht hT (t.eval y) (m.eval_cap c h t form y)
      (t.finite y).aestronglyMeasurable du
    let V := Tensor.twist (inversion q) (inversion_mp q) (inversionPhase q b)
      (inversionPhase_unit q b) (inversionPhase_measurable c h b)
    (1-0.535*0.04)/(1+0.535*0.04)*‖du‖^2 ≤ ⟪du+B,du⟫_ℝ ∧
    ‖B‖ ≤ Tensor.s ‖y‖*‖y‖*‖du‖ ∧
    ‖addPart V B‖ ≤ Tensor.plus ‖y‖ (Real.sqrt (First.sq (M).v) / ‖y‖^2)*‖y‖^2*‖du‖ + Tensor.s ‖y‖*‖y‖*‖subPart V du‖ := by
  have caps := m.reflected_caps c h t form s l hl y g ph
  refine Tensor.field_estimates (z:=Real.sqrt (First.sq (M).v) / ‖y‖^2) ht hT (t.eval y)
    (fun x => inversionPhase q b x ^ 2 * star (t.eval y (inversion q x)))
    (m.eval_cap c h t form y) (fun x => (caps x).2.1) ?_ (t.finite y).aestronglyMeasurable
    (inversion q) (inversion_mp q) (inversionPhase q b) (inversionPhase_unit q b)
    (inversionPhase_measurable c h b) ?_ du
  · intro x
    rw [mul_assoc (2*0.535),div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
    exact (caps x).2.2
  · intro x
    simpa only [neg_sq] using (Green.reflect_cancel (inversionPhase q b x)
      (t.eval y (inversion q x)) (inversionPhase_unit q b x)).symm

#print axioms tensor_bounds
end
end Bolza.Quasi.Surface.Quadratics
