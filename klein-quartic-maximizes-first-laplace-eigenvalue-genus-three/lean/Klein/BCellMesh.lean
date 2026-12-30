import BCellFlags

/-! # Euler additivity from cell samples
Sample one point in the relative interior of each open cell of a
finite subdivision adapted to the circles. Count each vertex, edge
and face once. For a region, count the samples lying in the region.
These are compactly supported counts on open parts. -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

variable {X : Type}

def samples (s : Finset X) (U : Set X) : Finset X := s.filter fun x => x ∈ U
def tally (s : Finset X) (U : Set X) : ℤ := (samples s U).card

structure Mesh (X : Type) where
  vertices : Finset X
  edges : Finset X
  faces : Finset X

namespace Mesh
variable (p : Mesh X)

def chi (U : Set X) : ℤ := tally p.vertices U - tally p.edges U + tally p.faces U

theorem tally_add (s : Finset X) {U V : Set X} (d : Disjoint U V) :
    tally s (U ∪ V) = tally s U + tally s V := by
  have u : samples s (U ∪ V) = samples s U ∪ samples s V := by
    ext x
    simp [samples,and_or_left]
  have q : Disjoint (samples s U) (samples s V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp d (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  unfold tally
  rw [u,Finset.card_union_of_disjoint q,Nat.cast_add]

theorem add {U V : Set X} (d : Disjoint U V) : p.chi (U ∪ V) = p.chi U + p.chi V := by
  unfold chi
  rw [tally_add _ d,tally_add _ d,tally_add _ d]
  ring

variable [TopologicalSpace X] {A : Set X}

theorem outer (s : List (Exterior A)) (n : s.Nodup) :
    p.chi (⋃ u ∈ s, u.region) = (s.map fun u => p.chi u.region).sum := by
  induction s with
  | nil => simp [chi,tally,samples]
  | cons r rs ih =>
    obtain ⟨ne,h⟩ := List.nodup_cons.mp n
    have d : Disjoint r.region (⋃ u ∈ rs, u.region) := by
      apply disjoint_left.mpr
      intro x hx e
      obtain ⟨q,a⟩ := mem_iUnion.mp e
      obtain ⟨m,f⟩ := mem_iUnion.mp a
      exact ne ((Exterior.eq_of_touch f hx) ▸ m)
    rw [List.map_cons,List.sum_cons,← ih h,← p.add d]
    congr 1
    ext x
    simp

theorem total [LocallyConnectedSpace X] {n : ℕ} (q : Collars A (Fin n))
    (c : IsPreconnected (univ : Set X)) :
    p.chi univ = p.chi A + (q.pieces.map fun u => p.chi u.region).sum := by
  have t : (⋃ u ∈ q.pieces, u.region) = Aᶜ := by
    ext x
    simp only [mem_iUnion,exists_prop]
    constructor
    · rintro ⟨u,_,h⟩
      exact u.outside h
    · intro h
      exact ⟨⟨_,x,h,rfl⟩,q.all c _,mem_connectedComponentIn h⟩
  rw [← p.outer _ q.unique,t,← p.add disjoint_compl_right,union_compl_self]

#print axioms total
end Mesh
end
end Klein.Primitive.Lifted.Darts
