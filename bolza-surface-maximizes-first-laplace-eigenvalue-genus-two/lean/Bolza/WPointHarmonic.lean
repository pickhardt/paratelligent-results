import WPointAnalytic
import WNormDirections

/-! # Uniform point evaluation on the real harmonic space

The expansion holds as an identity of almost everywhere classes.
Full support promotes the estimate to each point of every
representative with continuous magnitude. -/
namespace Bolza.Quasi.Surface.WeightData
open MeasureTheory Moment MassField Deformation Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors} (w : WeightData q b) (c : Tube.Centered p)
    (f : Fin 3 → X → ℂ) (rep : ∀ i, f i =ᵐ[area ν] w.field i)
    (germs : ∀ i x, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun z => ‖f i (p x z)‖) =ᶠ[𝓝 0] (fun z => (1 - ‖z‖^2)^2 * ‖A z‖))

include c rep germs

variable (u : Fin 3 → Lp ℂ 2 (area ν)) (hu : Orthonormal ℂ u)
    (ur : ∀ i, (u i : X → ℂ) =ᵐ[area ν] w.field i)
    (H : Submodule ℝ (Lp ℂ 2 (area ν))) (rank : Module.finrank ℝ H = 6)
    (mem : ∀ i, u i ∈ H) (rot : ∀ i, (-Complex.I) • u i ∈ H)
    {a : Lp ℂ 2 (area ν)} (ha : a ∈ H)
include hu ur rank mem rot ha

theorem harmonic_bound_ae : ∀ᵐ y ∂area ν, ‖a y‖ ≤ 0.535 * ‖a‖ := by
  have span : a ∈ Submodule.span ℂ (Set.range u) := by
    rw [← Weight.span hu H rank mem rot] at ha
    exact ha
  obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp span
  have eq : ‖a‖ = Real.sqrt (∑ i, ‖s i‖^2) := by
    rw [← hs,← Weight.power hu s,Real.sqrt_sq (norm_nonneg _)]
  have h : (a : X → ℂ) =ᵐ[area ν] fun y => ∑ i, s i * f i y := by
    rw [← hs]
    exact Weight.sum_ae f (fun i => (ur i).trans (rep i).symm) s
  filter_upwards [h] with y hy
  rw [hy,eq]
  exact w.linear_bound c f rep germs s y

theorem harmonic_bound {v : X → ℂ} (hv : v =ᵐ[area ν] a)
    (hc : Continuous (fun x => ‖v x‖)) (x : X) : ‖v x‖ ≤ 0.535 * ‖a‖ := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  have h : ∀ᵐ y ∂area ν, ‖v y‖ ≤ 0.535 * ‖a‖ := by
    filter_upwards [hv,w.harmonic_bound_ae c f rep germs u hu ur H rank mem rot ha] with y e b
    rw [e]
    exact b
  have cl := isClosed_le hc (continuous_const (y := 0.535 * ‖a‖))
  have hx := Measure.dense_of_ae h x
  rw [cl.closure_eq] at hx
  exact hx

#print axioms harmonic_bound_ae
#print axioms harmonic_bound
end
end Bolza.Quasi.Surface.WeightData
