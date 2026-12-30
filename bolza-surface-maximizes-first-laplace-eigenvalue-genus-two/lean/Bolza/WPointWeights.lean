import WPointDisk
import WPointOrbit
import WNorm
import ProjResult

/-! # Everywhere sampling for the mass argument

The continuous representative can be obtained from the pointwise
norms of smooth quadratic differentials. Their phases can be chosen
in arbitrary measurable frames. -/
namespace Bolza.Quasi.Surface.WeightData
open MeasureTheory Moment MassField Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors} (w : WeightData q b) (c : Tube.Centered p)

include c in
omit [CompactSpace X] in
theorem samples {F : X → ℝ} (hF : Continuous F)
    (agree : ∀ᵐ x ∂area ν, F x = rms (fun i => w.field i x))
    (x : X) : Nonempty (PointSample Cub.actual.q allowance.m (F x)) := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  have hw := Weight.raw_witnesses (triangleAtlas ν q.res q.lengths q.orbit charts) w.raw
    q.reaches (weight_law q b w.raw w.old) (weight_base q w.raw w.base)
  exact PointSample.of_coefficients Cub.actual.beltrami.1 Cub.actual.beltrami.2
    (allowance.bounds Cub.actual.norms.2.2.1).2.2.1 (show 2*0.535*allowance.q ≤ allowance.m from le_rfl)
    w.raw w.field w.close hw hF agree x

include c in
omit [CompactSpace X] in
theorem samples_of_norms (f : Fin 3 → X → ℂ)
    (cont : ∀ i, Continuous (fun x => ‖f i x‖))
    (rep : ∀ i, f i =ᵐ[area ν] w.field i)
    (x : X) : Nonempty (PointSample Cub.actual.q allowance.m (rms fun i => f i x)) := by
  apply w.samples c (F := fun x => rms (fun i => f i x)) _ _ x
  · unfold rms
    exact (continuous_finset_sum _ (fun i _ => (cont i).pow 2)).div_const 3
  · filter_upwards [ae_all_iff.mpr rep] with y e
    exact congrArg rms (funext e)

#print axioms samples
#print axioms samples_of_norms
end
end Bolza.Quasi.Surface.WeightData
