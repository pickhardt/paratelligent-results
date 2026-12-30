import TwentyFields

/-! # Transferring tilewise estimates to the surface

The tile map is a measurable embedding on the reference triangle, which
carries all its area. Passing through this subtype lets us transfer even
predicates for which measurability has not been established.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

theorem transfer (F : X → Prop)
    (a : ∀ k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, F (q.grid.chart k z)) :
    ∀ᵐ y ∂area ν, F y := by
  have full : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, z ∈ Triangle.T := by
    rw [← Triangle.image, Triangle.valid.image]
    apply (ae_withDensity_iff Triangle.weight_meas).mpr
    filter_upwards [ae_restrict_mem (Triangle.triangle_meas Triangle.P Triangle.Q)] with z hz
    exact fun _ => hz
  have h := (map_comap_subtype_coe Triangle.measurable_T _).trans
    (Measure.restrict_eq_self_of_ae_mem full)
  have cover : (⋃ k, q.grid.tile k) =ᵐ[area ν] Set.univ := q.grid.cover
  rw [← Measure.restrict_univ (μ := area ν), ← ae_restrict_congr_set cover,
    ae_restrict_iUnion_iff]
  intro k
  let C : Triangle.Plane → X := q.grid.chart k
  have ch : MeasurePreserving C (Triangle.area Triangle.P Triangle.Q)
      ((area ν).restrict (q.grid.tile k)) := q.grid.maps k
  have e : MeasurableEmbedding (C ∘ (Subtype.val : Triangle.T → Triangle.Plane)) :=
    emb q.res q.lengths q.orbit charts k
  rw [← ch.map_eq, ← h, Measure.map_map ch.measurable measurable_subtype_coe, e.ae_map_iff]
  have ak := a k
  rw [← h, (MeasurableEmbedding.subtype_coe Triangle.measurable_T).ae_map_iff] at ak
  exact ak

theorem pull {d : ℕ} {M : Mat d} {code : ℝ → ℝ → Fin d → ℝ}
    (r : Raw q M code) (i : Fin d) (P : X → ℝ → Prop)
    (a : ∀ k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      P (q.grid.chart k z) (transform M (Flag.word k)
        (code (Triangle.unparam z).1 (Triangle.unparam z).2) i)) :
    ∀ᵐ y ∂area ν, P y (r.val i y) := by
  apply q.transfer
  intro k
  filter_upwards [a k, r.paint k] with z hz eq
  rwa [eq i]

#print axioms transfer
#print axioms pull
end
end Bolza.Quasi.Surface.Layout
