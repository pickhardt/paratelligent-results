import BWall

namespace Klein.CellComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving Pf Pf.Homology Short Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! A crossing of the geodesic representatives would realize the
missing pair of sectors for two disjoint boundary lifts. -/
variable {l : ℕ → ℝ} {C : Cycles l} {D : Pants.Weave.Deck C.surface}
    {a : Anchored D} {i j : ℕ} {r s : ℝ}

variable {J : Frames a} {P Q : Set C.Point}

theorem Wall.clear (u : Wall J i P) (v : Wall J j Q) (d : Disjoint P Q) :
    Clear J i j := by
  let w := max u.width v.width
  refine ⟨w,fun g => ?_⟩
  obtain ⟨b,c,k⟩ := u.sector v d g
  refine ⟨!b,!c,fun p h x y => ?_⟩
  have l : u.width ≤ w := le_max_left _ _
  have m : v.width ≤ w := le_max_right _ _
  rcases k p h with t|t
  · apply u.far p h (!b) _ (by simpa using t)
    cases b <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] at x ⊢ <;> linarith
  · apply v.far _ (((J.T g).time _).mpr h) (!c) _ (by simpa using t)
    cases c <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] at y ⊢ <;> linarith

theorem Wall.meet (u : Wall J i P) (v : Wall J j Q) (ne : i ≠ j)
    (h : ∃ s t, C.path i s = C.path j t) : (P ∩ Q).Nonempty := by
  obtain ⟨s,t,e⟩ := h
  by_contra k
  exact (u.clear v (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp k))).disjoint ne e

#print axioms Wall.meet
end
end Klein.CellComparison
