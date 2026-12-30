import ULabels
import UCompact
import UTriangleCompact

/-! The orbit of a disk point has a representative in the closed
triangle. A label suffices to recover the original point up to a
principal congruence motion. -/
namespace Klein.Stability.Tiles.Triangulation.DeckFrame
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

theorem reduce_disk {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ w ∈ Hurwitz.region, ∃ p : DeckFrame, p.atZ w = z := by
  let E (i : Symmetry.G) := {u | ∃ p : DeckFrame, p.Named i ∧ p.atZ z = u}
  have mem (p : DeckFrame) : p.atZ z ∈ ⋃ i, E i := by
    obtain ⟨i,hi⟩ := p.label_exists
    exact Set.mem_iUnion.mpr ⟨i,p,hi,rfl⟩
  have inside (i : Symmetry.G) : ∀ u ∈ E i, ‖u‖ < 1 := by
    rintro _ ⟨p,_,rfl⟩
    exact p.maps hz
  have bounded : ∀ u ∈ ⋃ i, E i, ‖u‖ < 1 := by
    intro u hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    exact inside i u hi
  have low : ∃ x ∈ ⋃ i, E i, ∀ y ∈ ⋃ i, E i, ‖x‖ ≤ ‖y‖ := by
    refine least_orbit E inside ?_ ⟨_,mem id⟩
    rintro i _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _
    exact p.equivalent q hp hq hz
  have closed (r : DeckFrame) : ∀ x ∈ ⋃ i, E i, r.atZ x ∈ ⋃ i, E i := by
    intro x hx
    obtain ⟨i,p,_,rfl⟩ := Set.mem_iUnion.mp hx
    rw [←r.compose p hz]
    exact mem _
  obtain ⟨w,hw,h⟩ := Hurwitz.reduce_to_region _ bounded low
    (by simpa only [wall2] using closed w2)
    (by simpa only [wall1] using closed w1)
    (by simpa only [wall0] using closed w0)
  obtain ⟨i,p,_,rfl⟩ := Set.mem_iUnion.mp hw
  exact ⟨_,h,p.inv,p.reverse hz⟩

theorem covers {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ w ∈ Hurwitz.region, ∃ i, ∀ p : DeckFrame,
      p.Named i → Related Hurwitz.gamma (p.atZ w) z := by
  obtain ⟨w,hw,q,rfl⟩ := reduce_disk hz
  obtain ⟨i,hi⟩ := q.label_exists
  exact ⟨w,hw,i,fun p hp => p.equivalent q hp hi hw.1⟩

#print axioms reduce_disk
#print axioms covers
end
end Klein.Stability.Tiles.Triangulation.DeckFrame

