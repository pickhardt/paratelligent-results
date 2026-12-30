import EObstruction

/-! # Three triangular faces determine the six cuff readings -/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

def Coherent (d : Fin 6 → Code) := (∀ i, d i = 0) ∨ (∀ i, d i = 3)

theorem three_faces (d : Fin 6 → Code)
    (a : RegularTriple (d 1) (d 3) (d 0))
    (b : RegularTriple (d 2) (d 5) (d 1))
    (c : RegularTriple (d 0) (d 4) (d 2)) : Coherent d := by
  obtain ⟨e13,e30,h⟩ := a
  obtain ⟨e25,e51,_⟩ := b
  obtain ⟨e04,_,_⟩ := c
  have h0 := (e13.trans e30).symm
  have h2 := e25.trans e51
  have h3 := e13.symm
  have h4 := e04.symm.trans h0
  have all (i : Fin 6) : d i = d 1 := by
    fin_cases i
    · exact h0
    · rfl
    · exact h2
    · exact h3
    · exact h4
    · exact e51
  exact h.imp (fun t i => (all i).trans t) (fun t i => (all i).trans t)

/-- No systolic hypothesis or classification of surfaces is used here. -/
theorem coherent_or_short (p : Marking) (hw : ∀ i, width p i = 4*scale)
    (d : Fin 6 → Code) (hr : ∀ i, ∃ n : ℤ, shift p i = (digit (d i):ℝ)*scale + n*(8*scale)) :
    Coherent d ∨ ShortLoop (Glued p) := by
  rcases check_faces (d 1) (d 3) (d 0) with a | h
  case inr => exact Or.inr (obstruction p hw d hr (0,0) (2,0) (1,2) 1 3 0 (by decide) _ h)
  rcases check_faces (d 2) (d 5) (d 1) with b | h
  case inr => exact Or.inr (obstruction p hw d hr (0,1) (3,0) (2,2) 2 5 1 (by decide) _ h)
  rcases check_faces (d 0) (d 4) (d 2) with c | h
  case inr => exact Or.inr (obstruction p hw d hr (0,2) (1,0) (3,2) 0 4 2 (by decide) _ h)
  exact Or.inl (three_faces d a b c)

#print axioms coherent_or_short
end
end Klein.Hexagonal.KleinMap
