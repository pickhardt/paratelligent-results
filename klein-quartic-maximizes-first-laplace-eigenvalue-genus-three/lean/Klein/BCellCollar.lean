import BCellOpen

/-! # A boundary circle belongs to exactly one exterior component -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

variable {X B : Type} [TopologicalSpace X] {A : Set X}

structure Collars (A : Set X) (B : Type) where
  closed : IsClosed A
  full : closure (interior A) = A
  inner : IsConnected (interior A)
  circle : B → Set X
  nonempty : ∀ b, (circle b).Nonempty
  separate : ∀ b c, b ≠ c → Disjoint (circle b) (circle c)
  boundary : frontier A = ⋃ b, circle b
  collar : B → Set X
  open_collar : ∀ b, IsOpen (collar b)
  contains : ∀ b, circle b ⊆ collar b
  outer : ∀ b, IsConnected (collar b \ A)

namespace Collars
variable (p : Collars A B)

def adj (b : B) : Exterior A :=
  let x := (p.outer b).nonempty.choose
  ⟨_,x,(p.outer b).nonempty.choose_spec.2,rfl⟩

theorem near (b : B) : p.collar b \ A ⊆ (p.adj b).region :=
  (p.outer b).isPreconnected.subset_connectedComponentIn
    (p.outer b).nonempty.choose_spec (fun _ h => h.2)

theorem rim {x : X} {b : B} (h : x ∈ p.circle b) : x ∈ frontier A := by
  rw [p.boundary]
  exact mem_iUnion.mpr ⟨b,h⟩

theorem meets {b : B} {x : X} (q : x ∈ p.circle b) (u : Exterior A) :
    x ∈ frontier u.region ↔ p.adj b = u := by
  constructor
  · intro h
    obtain ⟨z,c,v⟩ := mem_closure_iff.mp h.1 _ (p.open_collar b) (p.contains b q)
    exact Exterior.eq_of_touch (p.near b ⟨c,u.outside v⟩) v
  · rintro rfl
    have t : x ∈ closure Aᶜ := by rw [closure_compl]; exact (p.rim q).2
    have y : x ∈ A := p.closed.closure_eq ▸ (p.rim q).1
    exact ⟨closure_mono (p.near b) ((p.open_collar b).inter_closure ⟨p.contains b q,t⟩),
      fun h => (p.adj b).outside (interior_subset h) y⟩

variable [LocallyConnectedSpace X]

theorem fringe (u : Exterior A) :
    frontier u.region = ⋃ b : B, ⋃ _ : p.adj b = u, p.circle b := by
  ext x
  simp only [mem_iUnion,exists_prop]
  constructor
  · intro h
    have e := u.frontier_subset p.closed h
    rw [p.boundary] at e
    obtain ⟨b,q⟩ := mem_iUnion.mp e
    exact ⟨b,(p.meets q u).mp h,q⟩
  · rintro ⟨b,w,q⟩
    exact (p.meets q u).mpr w

theorem onto (c : IsPreconnected (univ : Set X)) : Function.Surjective p.adj := by
  intro u
  obtain ⟨x,h⟩ := u.touches c (p.inner.nonempty.mono interior_subset)
  rw [p.fringe] at h
  obtain ⟨b,g⟩ := mem_iUnion.mp h
  obtain ⟨e,_⟩ := mem_iUnion.mp g
  exact ⟨b,e⟩

#print axioms fringe
#print axioms onto
end Collars
end
end Klein.Primitive.Lifted.Darts
