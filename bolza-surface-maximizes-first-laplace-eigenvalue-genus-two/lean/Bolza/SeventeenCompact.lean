import SeventeenDeck

/-! # A compact set of representatives in the universal disk

At a lift of each base point choose a compact neighborhood contained
in the disk. The interiors of the projected neighborhoods cover the
surface. A finite subcover gives a compact set of lifts. -/
namespace Bolza.Tube
open Set Metric Topology

theorem compact_reps {X : Type} [TopologicalSpace X] [CompactSpace X] {p : ℂ → X}
    (op : ∀ z ∈ ball (0:ℂ) 1, ∀ V ∈ 𝓝 z, p '' V ∈ 𝓝 (p z))
    (onto : ∀ y, ∃ z ∈ ball (0:ℂ) 1, p z = y) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball (0:ℂ) 1 ∧ ∀ y, ∃ z ∈ K, p z = y := by
  choose z hz he using onto
  choose V hc hv hs using fun y => exists_compact_subset isOpen_ball (hz y)
  have cover : (univ : Set X) ⊆ ⋃ x, interior (p '' V x) := by
    intro y _
    refine mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr ?_⟩
    have h := op (z y) (hz y) (V y) (mem_interior_iff_mem_nhds.mp (hv y))
    rwa [he y] at h
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  refine ⟨⋃ x ∈ s, V x, s.isCompact_biUnion (fun x _ => hc x),
    iUnion₂_subset (fun x _ => hs x), ?_⟩
  intro y
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (h (mem_univ y))
  obtain ⟨w,hw,eq⟩ := interior_subset hy
  exact ⟨w,mem_iUnion₂.mpr ⟨x,hx,hw⟩,eq⟩

#print axioms compact_reps
end Bolza.Tube
