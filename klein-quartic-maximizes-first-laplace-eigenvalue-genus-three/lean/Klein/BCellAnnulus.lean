import BCellCollar

/-! # Locating the annulus between freely homotopic boundary circles
The annulus criterion only gives an open annulus somewhere in the
surface. If its frontier is the frontier of the subsurface and the
inside has different Euler characteristic, the annulus is the entire
outside. -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

variable {X B : Type} [TopologicalSpace X] {A U V : Set X}

theorem stay_open (c : IsPreconnected V) (h : IsOpen U)
    (away : ∀ x ∈ V, x ∉ frontier U) {x : X} (s : x ∈ V) (t : x ∈ U) : V ⊆ U := by
  have cov : V ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases a : y ∈ U
    · exact Or.inl a
    · exact Or.inr (fun k => away y hy (by rw [h.frontier_eq]; exact ⟨k,a⟩))
  intro y hy
  rcases cov hy with e|e
  · exact e
  · obtain ⟨_,_,p,q⟩ := c _ _ h isClosed_closure.isOpen_compl cov ⟨x,s,t⟩ ⟨y,hy,e⟩
    exact (q (subset_closure p)).elim

namespace Collars
variable (p : Collars A B)
include p

theorem open_face (op : IsOpen U) (conn : IsConnected U) (f : frontier U = frontier A)
    (ne : U ≠ interior A) : ∃ u : Exterior A, u.region = U := by
  have off : ∀ x ∈ U, x ∉ frontier A := by
    rw [← f,op.frontier_eq]
    exact fun _ e h => h.2 e
  have fi : frontier (interior A) = frontier A := by
    rw [frontier,interior_interior,p.full,frontier,p.closed.closure_eq]
  have out : U ⊆ Aᶜ := by
    intro x hx h
    have a : x ∈ interior A := by
      apply Classical.byContradiction; intro t
      exact off x hx ⟨subset_closure h,t⟩
    apply ne
    exact Set.Subset.antisymm (stay_open conn.2 isOpen_interior (fi.symm ▸ off) hx a)
      (stay_open p.inner.2 op (fun _ e k => (f ▸ k : _ ∈ frontier A).2 e) a hx)
  obtain ⟨x,hx⟩ := conn.1
  let u : Exterior A := ⟨_,x,out hx,rfl⟩
  have s : U ⊆ u.region := conn.2.subset_connectedComponentIn hx out
  have outside : ∀ z ∈ u.region, z ∉ frontier U := by
    rw [f,frontier,p.closed.closure_eq]
    exact fun _ a b => u.outside a b.1
  exact ⟨u,Set.Subset.antisymm (stay_open u.connected.2 op outside (s hx) hx) s⟩

theorem only [LocallyConnectedSpace X] (c : IsPreconnected (univ : Set X))
    (u : Exterior A) (h : frontier u.region = frontier A) (w : Exterior A) : w = u := by
  obtain ⟨b,rfl⟩ := p.onto c w
  obtain ⟨x,q⟩ := p.nonempty b
  exact (p.meets q u).mp (h.symm ▸ p.rim q)

#print axioms open_face
#print axioms only
end Collars
end
end Klein.Primitive.Lifted.Darts
