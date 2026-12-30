import UPlace

/-! A descent principle on signed frames. A counterexample of minimal
radial displacement has its image of the origin in the arithmetic triangle. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz
namespace DeckFrame

theorem descent (P : DeckFrame → Prop) (base : ∀ p : DeckFrame, p.atZ 0 ∈ region → P p)
    (back : ∀ n : Fin 3, ∀ p, P ((wall n).mul p) → P p) (p : DeckFrame) : P p := by
  by_contra bad
  let E := fun i => {x : ℂ | ∃ q : DeckFrame, q.Named i ∧ ¬ P q ∧ q.atZ 0 = x}
  have exists_bad (q : DeckFrame) (e : ¬ P q) : q.atZ 0 ∈ ⋃ i, E i := by
    obtain ⟨i,h⟩ := q.label_exists
    exact Set.mem_iUnion.mpr ⟨i,q,h,e,rfl⟩
  have size (i) : ∀ x ∈ E i, ‖x‖ < 1 := by
    rintro _ ⟨q,_,_,rfl⟩
    exact q.maps (by simp)
  have h : ∀ x ∈ ⋃ i, E i, ‖x‖ < 1 := by
    intro x hx
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp hx
    exact size i _ m
  have low : ∃ x ∈ ⋃ i, E i, ∀ y ∈ ⋃ i, E i, ‖x‖ ≤ ‖y‖ := by
    refine least_orbit E size ?_ ⟨_,exists_bad p bad⟩
    rintro i _ ⟨q,m,_,rfl⟩ _ ⟨r,n,_,rfl⟩ _
    exact q.equivalent r m n (by simp)
  have closed (n : Fin 3) : ∀ x ∈ ⋃ i, E i, (wall n).atZ x ∈ ⋃ i, E i := by
    intro x hx
    obtain ⟨_,q,_,e,rfl⟩ := Set.mem_iUnion.mp hx
    rw [←compose _ _ (by simp)]
    exact exists_bad _ (fun u => e (back n q u))
  obtain ⟨x,t,m⟩ := reduce_to_region _ h low
    (by simpa only [show wall 2 = w2 by rfl,wall2] using closed 2)
    (by simpa only [show wall 1 = w1 by rfl,wall1] using closed 1)
    (by simpa only [show wall 0 = w0 by rfl,wall0] using closed 0)
  obtain ⟨_,q,_,e,rfl⟩ := Set.mem_iUnion.mp t
  exact e (base q m)

theorem axes (P : DeckFrame → Prop)
    (base : ∀ p : DeckFrame, p.pos = true → p.q.b eta = 0 → p.q.c eta = 0 → p.q.d eta = 0 → P p)
    (back : ∀ n : Fin 3, ∀ p, P ((wall n).mul p) → P p)
    (p : DeckFrame) (c : p.q.c eta = 0) (d : p.q.d eta = 0)
    (ab : p.q.a eta = 0 ∨ p.q.b eta = 0) : P p := by
  have pos (q : DeckFrame) (b : q.pos = true) (h : q.q.c eta = 0) (k : q.q.d eta = 0)
      (t : q.q.a eta = 0 ∨ q.q.b eta = 0) : P q := by
    rcases t with r|r
    · apply back 2
      apply back 1
      apply base <;> simp [wall,w1,w2,mul,twist,e0,i0,Hurwitz.mul,Hurwitz.flip,b,r,h,k]
    · exact base q b r h k
  cases b : p.pos
  · apply back 2
    apply pos <;> simp [wall,w2,mul,twist,e0,Hurwitz.mul,Hurwitz.flip,b,c,d,ab]
  · exact pos p b c d ab

#print axioms axes
#print axioms descent
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
