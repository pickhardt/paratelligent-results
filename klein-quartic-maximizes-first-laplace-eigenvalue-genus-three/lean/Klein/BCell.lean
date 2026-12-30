import BCellSum
import BCellBand

/-! # The neighborhood of a marked triple
A single marked point locates the connected graph. No arc coverage
field, list of exterior components, boundary partition, or assertion
about parallel occurrences is required as an input. -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ} [TopologicalSpace a.Point]

structure Cellular (C : Catalog a) (m : Marks a i j k) (v : List (Option ℕ)) where
  S : C.Surface
  data : Cutting C S (uncapped v)
  point : a.path i m.I.s ∈ interior (C.inside S)
  clear : ∀ b, ∀ u ∈ [i,j,k], Disjoint (Set.range (a.path u)) (data.collars.circle b)
  extra : Arc → ℕ
  subdivision : FaceCount.Refines
    (FaceCount.bands (3 + ∑ x, extra x) (∑ x, (1 + extra x)) (caps v))
    (FaceCount.samplesIn data.mesh (C.inside S))

namespace Cellular
variable {C : Catalog a} {m : Marks a i j k} {v : List (Option ℕ)}
    (d : Cellular C m v) (path : ∀ j, Continuous (a.path j))

def chamber := connectedComponentIn (⋃ b, d.data.collars.circle b)ᶜ (a.path i m.I.s)

theorem center_mem : a.path i m.I.s ∈ (⋃ b, d.data.collars.circle b)ᶜ := by
  rw [← d.data.collars.boundary]
  exact fun e => e.2 d.point

theorem inner : d.chamber = interior (C.inside d.S) := by
  have p := d.data.collars
  have q : frontier (interior (C.inside d.S)) = frontier (C.inside d.S) := by
    rw [frontier,interior_interior,p.full,frontier,p.closed.closure_eq]
  apply Set.Subset.antisymm
  · apply stay_open isPreconnected_connectedComponentIn isOpen_interior _
      (mem_connectedComponentIn d.center_mem) d.point
    intro y hy
    rw [q,d.data.collars.boundary]
    exact connectedComponentIn_subset _ _ hy
  · apply p.inner.2.subset_connectedComponentIn d.point
    rw [← d.data.collars.boundary]
    exact fun _ h e => e.2 h

theorem enclosed : C.inside d.S = closure d.chamber := by
  rw [d.inner,d.data.collars.full]

include path in
theorem locate (u : ℕ) (h : u ∈ [i,j,k]) (r : ℝ)
    (e : a.path u r ∈ interior (C.inside d.S)) (s : ℝ) :
    a.path u s ∈ interior (C.inside d.S) := by
  rw [← d.inner] at e ⊢
  have q : Set.range (a.path u) ⊆ (⋃ b, d.data.collars.circle b)ᶜ := by
    intro y hy z
    obtain ⟨b,t⟩ := mem_iUnion.mp z
    exact disjoint_left.mp (d.clear b _ h) hy t
  unfold chamber at e ⊢
  rw [connectedComponentIn_eq e]
  exact (isPreconnected_range (path u)).subset_connectedComponentIn
    (mem_range_self r) q (mem_range_self s)

include path in
theorem inside : containsArcs m C d.S := by
  have hi := d.locate path i (by simp) m.I.s d.point
  have b : a.path i m.I.s = a.path j m.J.r := (a.center m.base).2.2.2
  have s : a.path k m.K.s = a.path i m.I.r := (a.center m.side).2.2.2
  have hj := d.locate path j (by simp) m.J.r (b ▸ d.point)
  have hk := d.locate path k (by simp) m.K.s (s.symm ▸ hi m.I.r)
  intro x t _
  rw [d.enclosed,d.inner]
  apply subset_closure
  unfold Marks.pathAt Marks.carrier
  split
  · exact hi _
  split
  · exact hj _
  · exact hk _

theorem euler :
    2*C.genus d.S + C.holes d.S + caps v + 3 + (∑ x, d.extra x) =
      2 + ∑ x, (1 + d.extra x) := by
  have e := FaceCount.evaluate _ _ _ _ _ d.subdivision
  rw [d.data.center] at e
  omega

variable [LocallyConnectedSpace a.Point]
def cut (h : IsPreconnected (univ : Set a.Point)) : CutAlong C d.S (uncapped v) :=
  d.data.cut h

def neighborhood (h : IsPreconnected (univ : Set a.Point))
    (continuous : ∀ j, Continuous (a.path j)) : Neighborhood C m v where
  S := d.S
  inside := d.inside continuous
  parts := d.cut h
  extra := d.extra
  euler := d.euler

#print axioms neighborhood
end Cellular
end
end Klein.Primitive.Lifted.Darts
