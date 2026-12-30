import ANeighborhood
import Mathlib.Topology.Connected.LocallyConnected

/-! # Complementary components of a subsurface
Only a connected exterior collar is needed at each boundary circle.
The open faces of the complement are the actual connected components
in the point space. Their number and their incidences are outputs. -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

variable {X : Type} [TopologicalSpace X] {A : Set X}

def Exterior (A : Set X) :=
  {s : Set X // ∃ x ∈ Aᶜ, connectedComponentIn Aᶜ x = s}

namespace Exterior
def region (u : Exterior A) : Set X := u.val

theorem connected (u : Exterior A) : IsConnected u.region := by
  obtain ⟨s,x,hx,rfl⟩ := u
  exact isConnected_connectedComponentIn_iff.mpr hx

theorem outside (u : Exterior A) : u.region ⊆ Aᶜ := by
  obtain ⟨s,x,_,rfl⟩ := u
  exact connectedComponentIn_subset _ _

theorem eq_of_mem (u : Exterior A) {x : X} (h : x ∈ u.region) :
    u.region = connectedComponentIn Aᶜ x := by
  obtain ⟨s,y,_,rfl⟩ := u
  exact connectedComponentIn_eq h

theorem eq_of_touch {u v : Exterior A} {x : X} (h : x ∈ u.region) (e : x ∈ v.region) :
    u = v := by
  apply Subtype.ext
  exact (u.eq_of_mem h).trans (v.eq_of_mem e).symm

theorem isOpen [LocallyConnectedSpace X] (u : Exterior A) (h : IsClosed A) :
    IsOpen u.region := by
  obtain ⟨s,x,_,rfl⟩ := u
  exact h.isOpen_compl.connectedComponentIn

theorem frontier_subset [LocallyConnectedSpace X] (u : Exterior A) (h : IsClosed A) :
    frontier u.region ⊆ frontier A := by
  intro x hx
  have out := closure_mono u.outside hx.1
  rw [closure_compl] at out
  refine ⟨?_,out⟩
  by_contra n
  have cx : x ∈ Aᶜ := fun e => n (subset_closure e)
  let v : Exterior A := ⟨_,x,cx,rfl⟩
  have a : x ∈ v.region := mem_connectedComponentIn cx
  obtain ⟨_,q,r⟩ := mem_closure_iff.mp hx.1 _ (v.isOpen h) a
  have t := eq_of_touch q r
  rw [t] at a
  exact hx.2 ((u.isOpen h).interior_eq.symm ▸ a)

theorem touches (u : Exterior A)
    (c : IsPreconnected (univ : Set X)) (p : A.Nonempty) :
    (frontier u.region).Nonempty := by
  by_contra bad
  have b := Set.not_nonempty_iff_eq_empty.mp bad
  have t : IsClopen u.region := isClopen_iff_frontier_eq_empty.mpr b
  rcases c.subset_isClopen t (show (univ ∩ u.region).Nonempty by
    simpa using u.connected.nonempty) with f
  obtain ⟨x,hx⟩ := p
  exact u.outside (f (mem_univ x)) hx
end Exterior

#print axioms Exterior.frontier_subset
#print axioms Exterior.touches
end
end Klein.Primitive.Lifted.Darts
