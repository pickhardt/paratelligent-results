import WPointDensity
import WPointWeights

/-! # The pointwise Beltrami estimates for the chosen analytic representatives

In a measurable frame only the magnitudes are continuous. The a.e.
comparison, transported to all 96 sectors, supplies point samples
everywhere and hence a uniform bound for every complex combination. -/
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

theorem samples_of_analytic (x : X) :
    Nonempty (PointSample Cub.actual.q allowance.m (rms fun i => f i x)) :=
  w.samples_of_norms c f (fun i => c.norm_from_analytic (germs i)) rep x

theorem sampled_density :
    ∃ F : C(X,ℝ), (∀ x, F x = rms (fun i => f i x)) ∧
      (∀ᵐ x ∂area ν, F x = rms (fun i => w.field i x)) ∧
      ∀ x, Nonempty (PointSample Cub.actual.q allowance.m (F x)) := by
  obtain ⟨F,h,e⟩ := c.rms_representative (u := fun i x => w.field i x) rep germs
  exact ⟨F,h,e,w.samples c F.continuous e⟩

theorem density_bounds (x : X) :
    0.064098 ≤ rms (fun i => f i x) ∧ rms (fun i => f i x) ≤ 0.095192 := by
  obtain ⟨s⟩ := w.samples_of_analytic c f rep germs x
  have h := Radial.bounds s.point s.inside Cub.actual.beltrami.1 Cub.actual.beltrami.2
  have a := (allowance.bounds Cub.actual.norms.2.2.1).2.2.2
  constructor <;> linarith only [h.1,h.2,a,(abs_le.mp s.error).1,(abs_le.mp s.error).2]

/-- Uniform pointwise control with complex coefficients of arbitrary length. -/
theorem linear_bound (v : Fin 3 → ℂ) (x : X) :
    ‖∑ i, v i * f i x‖ ≤ 0.535 * Real.sqrt (∑ i, ‖v i‖^2) := by
  have hv : 0 ≤ ∑ i, ‖v i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := (w.density_bounds c f rep germs x).2
  have cap : (∑ i, ‖f i x‖^2) ≤ 0.535^2 := by
    unfold rms at h
    linarith only [h]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖f i x‖)
  have t : ‖∑ i, v i * f i x‖ ≤ ∑ i, ‖v i‖ * ‖f i x‖ := by
    simp only [← norm_mul]
    exact norm_sum_le _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hv,mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left cap hv))

#print axioms sampled_density
#print axioms density_bounds
#print axioms linear_bound
end
end Bolza.Quasi.Surface.WeightData
