import BCellMesh

/-! # General surface and annulus laws used for an embedded cut
The contour relation is for cellular embedded circles representing
the free class of an indexed geodesic. Circle occurrences are distinct
before straightening, even when their geodesic representatives agree. -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000
variable {l : ℕ → ℝ} {a : Cycles l} [TopologicalSpace a.Point]

structure Contour (a : Cycles l) [TopologicalSpace a.Point] (mesh : Mesh a.Point) where
  represents : Set a.Point → ℕ → Prop
  circle : ∀ P i, represents P i → mesh.chi P = 0
  essential : ∀ U, IsOpen U → IsConnected U → ∀ i, represents (frontier U) i → mesh.chi U ≠ 1
  annulus : ∀ P Q i, represents P i → represents Q i → Disjoint P Q →
    ∃ W, IsOpen W ∧ IsConnected W ∧ frontier W = P ∪ Q ∧ mesh.chi (closure W) = 0
  crossing : ∀ P Q i j, represents P i → represents Q j → i ≠ j →
    (∃ s t, a.path i s = a.path j t) → (P ∩ Q).Nonempty

structure Cutting (C : Catalog a) (S : C.Surface) (w : List ℕ) where
  mesh : Mesh a.Point
  law : Contour a mesh
  collars : Collars (C.inside S) (Fin w.length)
  numbering : Fin (C.holes S) ≃ Fin w.length
  labels : ∀ b, law.represents (collars.circle b) (w.get b)
  ambient : mesh.chi univ = -4
  center : mesh.chi (C.inside S) = 2 - 2 * (C.genus S : ℤ) - C.holes S
  genus : Exterior (C.inside S) → ℕ
  localEuler : ∀ u, mesh.chi u.region = 2 - 2 * (genus u : ℤ) - (collars.rims u).length

namespace Cutting
variable {C : Catalog a} {S : C.Surface} {w : List ℕ} (d : Cutting C S w)

include d
theorem holes : C.holes S = w.length := by
  simpa using Fintype.card_congr d.numbering

theorem pair {r s : ℕ} (hr : r ∈ w) (hs : s ∈ w) (ne : r ≠ s) :
    a.surface.meet r s = 0 := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs
  by_contra h
  have q := d.law.crossing _ _ _ _ (d.labels i) (d.labels j) ne
    ((a.surface.incidence _ _ ne).mp (Nat.pos_of_ne_zero h))
  exact q.ne_empty (Set.disjoint_iff_inter_eq_empty.mp
    (d.collars.separate _ _ (fun e => ne (congrArg w.get e))))

theorem not_one [LocallyConnectedSpace a.Point] (u : Exterior (C.inside S)) :
    d.mesh.chi u.region ≠ 1 := by
  intro h
  have n := d.localEuler u
  have l : (d.collars.rims u).length = 1 := by omega
  obtain ⟨b,e⟩ := List.length_eq_one_iff.mp l
  have q : frontier u.region = d.collars.circle b := by
    rw [d.collars.fringe]
    ext x
    simp only [mem_iUnion,exists_prop,← d.collars.at_rim,e,List.mem_singleton,exists_eq_left]
  exact d.law.essential _ (u.isOpen d.collars.closed) u.connected _ (q.symm ▸ d.labels b) h

theorem repeated (g : C.genus S ≠ 0) (i : ℕ) (e : w = [i,i]) :
    ∃ u : Exterior (C.inside S), frontier u.region = frontier (C.inside S) ∧
      d.mesh.chi u.region = 0 := by
  subst w
  let ix : Fin 2 := 0
  let iy : Fin 2 := 1
  have dis := d.collars.separate ix iy (by change (0 : Fin 2) ≠ 1; decide)
  obtain ⟨W,o,c,f,z⟩ := d.law.annulus _ _ i (d.labels ix) (d.labels iy) dis
  have b : frontier W = frontier (C.inside S) := by
    rw [f,d.collars.boundary]
    ext x
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (h|h)
      · exact ⟨ix,h⟩
      · exact ⟨iy,h⟩
    · rintro ⟨j,h⟩
      change Fin 2 at j
      fin_cases j
      · exact Or.inl h
      · exact Or.inr h
  have ne : W ≠ interior (C.inside S) := by
    intro q
    rw [q,d.collars.full,d.center,d.holes] at z
    simp only [List.length_cons,List.length_nil] at z
    omega
  have q : Disjoint W (frontier W) := by
    rw [o.frontier_eq]
    exact disjoint_left.mpr (fun _ h q => q.2 h)
  rw [closure_eq_self_union_frontier,d.mesh.add q,f,d.mesh.add dis,
    d.law.circle _ _ (d.labels ix),d.law.circle _ _ (d.labels iy),add_zero,add_zero] at z
  obtain ⟨u,rfl⟩ := d.collars.open_face o c b ne
  exact ⟨u,b,z⟩

#print axioms pair
#print axioms not_one
#print axioms repeated
end Cutting
end
end Klein.Primitive.Lifted.Darts
