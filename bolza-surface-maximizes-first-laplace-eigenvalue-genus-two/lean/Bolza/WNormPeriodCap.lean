import WNormPeriod
import WPointAnalytic

/-! # The uniform Beltrami estimate in period coordinates

The coefficient evaluation is complex linear at each point. Its phase
can vary with the chosen frame. The result uses the rank and Hermitian
pairing of the quadratic model. -/
namespace Bolza.Quasi.Surface.WeightData
open MeasureTheory Moment Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 19000

variable {X Q : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors} (w : WeightData q b) (c : Tube.Centered p)
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (value : X → Q →ₗ[ℂ] ℂ) (rank : Module.finrank ℂ Q = 3)
    (hermitian : ∀ u v, ⟪u,v⟫_ℂ = ∫ x, star (value x u) * value x v ∂area ν)
    (r : X → ℂ) (unit : ∀ x, ‖r x‖ = 1)
    (N : Fin 3 → Q)
    (columns : ∀ i, (fun x => r x * star (value x (N i))) =ᵐ[area ν] w.field i)
    (germs : ∀ i x, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun z => ‖value (p x z) (N i)‖) =ᶠ[𝓝 0] (fun z => (1 - ‖z‖^2)^2 * ‖A z‖))
    (u : Fin 3 → Lp ℂ 2 (area ν)) (hu : Orthonormal ℂ u)
    (rep : ∀ i, (u i : X → ℂ) =ᵐ[area ν] w.field i)

include c rank hermitian unit columns germs hu rep in
theorem period_cap (y : Q) (x : X) : ‖value x y‖ ≤ 0.535 * ‖y‖ := by
  have h := Weight.lift_gram value hermitian u hu r (ae_of_all _ unit) N
    (fun i => (rep i).trans (columns i).symm)
  letI : FiniteDimensional ℂ Q := FiniteDimensional.of_finrank_pos (by rw [rank]; decide)
  have full : Submodule.span ℂ (Set.range N) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by
      rw [finrank_span_eq_card h.linearIndependent,Fintype.card_fin,finrank_top,rank])
  have mem : y ∈ Submodule.span ℂ (Set.range N) := by rw [full]; exact Submodule.mem_top
  obtain ⟨s,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  let f (i : Fin 3) (a : X) := r a * star (value a (N i))
  have analytic : ∀ i x, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun z => ‖f i (p x z)‖) =ᶠ[𝓝 0] (fun z => (1 - ‖z‖^2)^2 * ‖A z‖) := by
    simp only [f,norm_mul,unit,norm_star,one_mul]
    exact germs
  have d := w.linear_bound c f columns analytic (fun i => star (s i)) x
  have e : ∑ i, star (s i) * f i x = r x * star (value x (∑ i, s i • N i)) := by
    rw [map_sum,star_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,star_mul']
    unfold f
    ring
  rw [e,norm_mul,unit,norm_star,one_mul] at d
  simp only [norm_star,← Weight.power h s,Real.sqrt_sq (norm_nonneg _)] at d
  exact d

#print axioms period_cap
end
end Bolza.Quasi.Surface.WeightData
