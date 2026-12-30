import DPort

/-! # Crossing control in the port coordinates

Clearance from nonincident sides rules out a jump to another cuff.
A seam crossing is possible only over an endpoint. There both frames
agree along the seam.
-/
namespace Klein.Hexagonal
open UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev portView (p : Marking) (P : Port) (s : ℝ) (c : Bool) (x : Hull) :=
  localFrame p P s c (develop (corners (width p) P.1) x)

theorem port_avoid (p : Marking) (P : Port) (s : ℝ)
    (hs : s ∈ Icc 0 (width p (edgeAt P.1 P.2))) :
    ∃ R > 0, ∀ (c : Bool) (x : Hull), dist (portView p P s c x) UnitVector.base < R →
      (∀ k a t, x = rim k a t → k = P.2) ∧
      (∀ j t, x = seamPoint j t → (s = 0 ∨ s = width p (edgeAt P.1 P.2)) ∧
        ∀ d, portView p P s c x = portView p P s d x) := by
  let u := rim P.2 (width p (edgeAt P.1 P.2)) s
  have ha : 0 < portA p P := width_pos p _
  have hb : 0 < portB p P := width_pos p _
  have hc : 0 < portC p P := width_pos p _
  obtain ⟨R,hR,h⟩ := clearance_nonincident ha hb hc u
  refine ⟨R,hR,?_⟩
  intro c x hd
  have hd' : chordCost (corners (width p) P.1) u x < R := by
    rw [chord_develop,← plane_dist,dist_comm,← (localFrame p P s c).dist_eq,
      local_anchor p P s hs c]
    exact hd
  have near (k : Fin 6) (hk : LiesOn k x) : LiesOn k u := by
    by_contra he
    exact (not_le.mpr hd') (h k he x hk)
  constructor
  · intro k a t he
    have hk := near _ (he.symm ▸ rim_liesOn k a t)
    have off : ∀ j l : Fin 3, (2 * (j.val : Fin 6) = 2 * (l.val : Fin 6) ∨
        2 * (j.val : Fin 6) = 2 * (l.val : Fin 6) - 1 ∨
        2 * (j.val : Fin 6) = 2 * (l.val : Fin 6) + 1) → j = l := by decide
    exact off k P.2 (incident_cases (rim_liesOn _ _ _) hk)
  · intro j t he
    have hj : LiesOn (2 * (j.val : Fin 6) + 1) x := he.symm ▸ seamPoint_liesOn j t
    have off : ∀ j l : Fin 3, 2 * (j.val : Fin 6) + 1 ≠ 2 * (l.val : Fin 6) := by decide
    have hz : (s = 0 ∨ s = width p (edgeAt P.1 P.2)) ∧ (portView p P s c x).x = 0 := by
      rcases port_incident p P s hs _ (near _ hj) with eq | ⟨eq,e⟩ | ⟨eq,e⟩
      · exact False.elim (off _ _ eq)
      · rw [eq] at hj
        exact ⟨.inl e,((local_tie p P s c x).1 e).2.mpr hj⟩
      · rw [eq] at hj
        exact ⟨.inr e,((local_tie p P s c x).2 e).2.mpr hj⟩
    refine ⟨hz.1,fun d => ?_⟩
    by_cases eq : d = c
    · rw [eq]
    have e : d = !c := (show ∀ u v : Bool, u ≠ v → u = !v by decide) d c eq
    rw [e]
    unfold portView
    rw [local_flip]
    exact equal_xy (show (portView p P s c x).x = -(portView p P s c x).x by rw [hz.2,neg_zero]) rfl

#print axioms port_avoid
end
end Klein.Hexagonal
