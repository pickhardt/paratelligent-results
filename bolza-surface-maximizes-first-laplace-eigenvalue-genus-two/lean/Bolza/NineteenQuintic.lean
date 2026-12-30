import NineteenRealization

/-! # Specialization to the area measure on the uniformized Bolza curve -/
namespace Bolza.Crossing
open MeasureTheory Quasi Quasi.Surface
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {B : Uniformized Geo.Quintic.base.moduli}

structure SurfaceCentral (B : Uniformized Geo.Quintic.base.moduli) where
  surface : letI := B.prob
            Realization B.ν B.cover B.charts
  iso : letI := B.prob
        Isometric B.cover surface.orbit.mirrors

namespace SurfaceCentral
variable (q : SurfaceCentral B)

include q in
theorem tight : |B.gap - Bolza.center| ≤ 0.000000464 := by
  letI := B.prob
  exact q.surface.tight B.centered

include q in
theorem enclosure : 3.838886 ≤ B.gap ∧ B.gap ≤ 3.838889 := by
  letI := B.prob
  exact q.surface.enclosure B.centered

theorem spectrum :
    letI := B.prob
    let l := q.surface.res.lam
    l 0 = B.gap ∧
    (∀ i, l i = l 0 ↔ i < 3) ∧
    (∀ i, l i = l 3 ↔ 3 ≤ i ∧ i < 7) ∧
    |l 3 - secondCenter| ≤ 0.00000243 ∧ 6 < l 7 := by
  letI := B.prob
  obtain ⟨h,k⟩ := q.surface.multiplicity B.centered q.iso
  obtain ⟨c⟩ := q.surface.cluster B.centered
  exact ⟨q.surface.first,h,k,c.location.2.1 3 le_rfl (by decide),c.location.2.2 7 le_rfl⟩

#print axioms tight
#print axioms spectrum
end SurfaceCentral
end
end Bolza.Crossing
