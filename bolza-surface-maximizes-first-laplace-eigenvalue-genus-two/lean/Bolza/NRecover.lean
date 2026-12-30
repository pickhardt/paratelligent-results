import NDivide
import HMonicModel

/-! # Recovering a weak one-form from the dimension bound

The six monic directions exhaust any real weak kernel of rank at most
six for a common core. The same conclusion applies when that core uses
only smooth tests.
-/
namespace Bolza.Geo.MonicFrames
open MeasureTheory PeriodSym.Curve Quasi Quasi.Weight Poincare.Center Filter Topology GeoProducts
open scoped InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 25000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p} {μ : Measure X} [IsFiniteMeasure μ]
    {ρ : Point → ℝ} {d : MonicDisks ρ}
    (k : MonicFrames c μ d) (a : Density ρ)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    {s : Stokes c μ} (D : (atlas c s).Core)
    (up : Module.rank ℝ D.diskTests.toLowering.harmonic ≤ 6)

include m up in
theorem range_of_bound :
    LinearMap.range (k.monicMap a.product m) = D.diskTests.toLowering.harmonic := by
  have inc : analyticSpan c μ ≤ D.diskTests.toLowering.harmonic := by
    apply Submodule.span_le.mpr
    rintro v ⟨y,e,h⟩
    exact analytic_mem D e h
  exact k.complete_range a.product m inc
    (rank_from_six ((k.monic_le a.product m).trans inc) (k.monic_rank a.product m) up)

private theorem cancel_phase (u f g b : ℂ) (hu : ‖u‖ = 1)
    (h : (u^2)⁻¹ * star b = star (u * f * (u * g))) : f * g = b := by
  have h' : star (u^2) = (u^2)⁻¹ :=
    (Complex.inv_eq_conj (by simp [norm_pow,hu] : ‖u^2‖ = 1)).symm
  rw [show u * f * (u * g) = u^2 * (f*g) by ring,star_mul',h'] at h
  have n := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)))
  exact star_injective (mul_left_cancel₀ n h.symm)

include m up in
theorem recover_form (emb : MeasurableEmbedding k.point) (f : Forms ρ)
    (products : ∀ i : Fin 2, ∃ u : Lp ℂ 2 μ, u ∈ D.diskTests.toLowering.harmonic ∧
      (u : X → ℂ) =ᵐ[μ] fun x =>
        star (k.w x * f (k.point x) * (k.w x * rawOmega ρ i (k.point x)))) :
    f ∈ a.space := by
  apply a.in_span
  intro i
  obtain ⟨u,hu,e⟩ := products i
  rw [← k.range_of_bound a m D up] at hu
  obtain ⟨q,rfl⟩ := hu
  refine ⟨q,?_⟩
  rw [← congrArg MeasureTheory.ae k.measure.map_eq,emb.ae_map_iff]
  filter_upwards [k.section_ae a.product m q,e] with x hq hx
  exact cancel_phase _ _ _ _ (k.unit x) (hq.symm.trans hx)

#print axioms range_of_bound
#print axioms recover_form
end
end Bolza.Geo.MonicFrames
