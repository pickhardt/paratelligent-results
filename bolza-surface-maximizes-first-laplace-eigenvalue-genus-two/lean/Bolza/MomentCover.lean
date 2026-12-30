import NineteenTilesAE
import GaussDisk

/-! # From chartwise identities to a statement on the surface

A null-measurable identity can first be enlarged to a measurable set
without changing it almost everywhere. The chart measures then give
full measure in each tile, and the tiles cover up to a null set. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Lens
attribute [local instance] Model.meas Model.finite
set_option maxHeartbeats 1500000

theorem of_tiles {m : Model} (a : TriangleCover m Triangle.P Triangle.Q)
    (E : m.X → Prop) (hE : NullMeasurableSet {x | E x} m.μ)
    (h : ∀ k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, E (a.chart k z)) :
    ∀ᵐ x ∂m.μ, E x := by
  obtain ⟨s,sub,ms,eq⟩ := hE.exists_measurable_superset_ae_eq
  have local_ae (k : Fin 96) : ∀ᵐ x ∂m.μ.restrict (a.tile k), x ∈ s := by
    rw [← (a.maps k).map_eq]
    apply (ae_map_iff (a.maps k).measurable.aemeasurable ms).mpr
    exact (h k).mono (fun _ e => sub e)
  have full := (ae_restrict_iUnion_iff a.tile (fun x => x ∈ s)).mpr local_ae
  rw [Measure.restrict_congr_set a.cover,Measure.restrict_univ] at full
  filter_upwards [full,eq] with x hx he
  exact he.mp hx

#print axioms of_tiles
end Bolza.Moment
