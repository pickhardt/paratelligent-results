import APathPlane

/-! # From a cover by closed pieces to walks in the dual graph
The pieces that can be reached by a walk and the remaining pieces
give two closed sets. A point in their intersection would supply
one more step of a walk. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Set Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 27000
open Passage
variable {l : ℕ → ℝ} {a : Cycles l} {c : L} {q : Complement a.v id c}

namespace Patches
variable {D : CutPlane a} (P : Patches D q)

def block (s : Set ℕ) : Set a.Point := ⋃ n ∈ (Set.Iio q.cells.length ∩ s), P.cell n

theorem block_closed (s : Set ℕ) :
    letI := D.space
    IsClosed (P.block s) := by
  letI := D.space
  exact ((Set.finite_Iio q.cells.length).inter_of_left s).isClosed_biUnion
    fun n h => P.closed n h.1

theorem inhabited (n : ℕ) (hn : n < q.cells.length) : (P.cell n).Nonempty := by
  obtain ⟨x,hx⟩ := (P.connected n hn).nonempty
  exact ⟨_,x,subset_closure hx,rfl⟩

include P in
theorem all_reached {r m : ℕ} (hr : r < q.cells.length) (hm : m < q.cells.length) :
    ∃ w, Walk c (banks q) r m w := by
  classical
  letI := D.space
  let s : Set ℕ := {i | ∃ w, Walk c (banks q) r i w}
  have cover : (univ : Set a.Point) ⊆ P.block s ∪ P.block sᶜ := by
    intro y _
    obtain ⟨n,hn,hy⟩ := P.cover y
    by_cases h : n ∈ s
    · exact Or.inl (mem_iUnion₂.mpr ⟨n,⟨hn,h⟩,hy⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨n,⟨hn,h⟩,hy⟩)
  have sep : univ ∩ (P.block s ∩ P.block sᶜ) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨y,⟨_,u,v⟩⟩
    obtain ⟨i,⟨hi,t⟩,hu⟩ := mem_iUnion₂.mp u
    obtain ⟨j,⟨hj,e⟩,hv⟩ := mem_iUnion₂.mp v
    have ne : i ≠ j := fun h => e (h ▸ t)
    obtain ⟨k,hk,b,ri,rj,_⟩ := P.overlap i hi j hj ne y hu hv
    obtain ⟨w,hw⟩ := t
    apply e
    exact ⟨w ++ [(k,b)],Passage.join hw (.step hk ri.symm (rj ▸ Walk.nil _))⟩
  have full := (isPreconnected_iff_subset_of_disjoint_closed.mp P.full)
    _ _ (P.block_closed s) (P.block_closed sᶜ) cover sep
  obtain ⟨x,hx⟩ := P.inhabited r hr
  have t : x ∈ P.block s := mem_iUnion₂.mpr ⟨r,⟨hr,⟨[],Walk.nil _⟩⟩,hx⟩
  have left : univ ⊆ P.block s := full.resolve_right fun k =>
    (Set.not_nonempty_iff_eq_empty.mpr sep) ⟨x,mem_univ _,t,k (mem_univ _)⟩
  change m ∈ s
  by_contra n
  obtain ⟨y,hy⟩ := P.inhabited m hm
  have e : y ∈ P.block sᶜ := mem_iUnion₂.mpr ⟨m,⟨hm,n⟩,hy⟩
  have w : y ∈ univ ∩ (P.block s ∩ P.block sᶜ) := ⟨mem_univ _,left (mem_univ _),e⟩
  rw [sep] at w
  exact w

include P in
theorem paths {i : ℕ} (hi : i ∈ c) (b : Bool) :
    ∃ w, Walk c (banks q) 0 (banks q i b) w :=
  P.all_reached (Nat.zero_lt_of_lt (bank_valid q hi b)) (bank_valid q hi b)

#print axioms paths
end Patches
end
end Klein.Primitive.Lifted
