import DHalfSplit
import DPort

/-! # The distance upper bound on a single side of the cuff

At a cuff endpoint both sheets are present. Split the geodesic
on the incident perpendicular and choose one preimage there.
Both sheets give the same point of the quotient at the split.
-/
namespace Klein.Hexagonal
open Real UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000

private theorem signed_opposite {c d : Bool} {u v : ℝ} (ne : c ≠ d)
    (h : (0 ≤ signed c u ∧ 0 ≤ signed d v) ∨ (signed c u ≤ 0 ∧ signed d v ≤ 0)) :
    (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v) := by
  cases c <;> cases d <;> simp [signed] at ne h
  · exact h.symm
  · exact h

private theorem axis_both (p : Marking) (P : Port) (s : ℝ) (k : Bool)
    (x : Hull) (r : UnitVector)
    (eq : localFrame p P s k (develop (corners (width p) P.1) x) = r)
    (hr : r.x = 0) (c : Bool) :
    localFrame p P s c (develop (corners (width p) P.1) x) = r := by
  by_cases h : c = k
  · rw [h,eq]
  have e : c = !k := by cases c <;> cases k <;> simp_all
  rw [e,local_flip,eq]
  apply vector_ext <;> simp only [reflectAxis,hr,neg_zero]

theorem local_upper (p : Marking) (P : Port) (s : ℝ)
    (hs : s ∈ Icc 0 (width p (edgeAt P.1 P.2))) (b : Bool) :
    ∃ R > 0, ∀ c d (x y : Hull),
      allows (width p (edgeAt P.1 P.2)) s b c →
      allows (width p (edgeAt P.1 P.2)) s b d →
      dist (localFrame p P s c (develop (corners (width p) P.1) x)) base < R →
      dist (localFrame p P s d (develop (corners (width p) P.1) y)) base < R →
      dist (place p P.1 c x) (place p P.1 d y) ≤
        dist (localFrame p P s c (develop (corners (width p) P.1) x))
          (localFrame p P s d (develop (corners (width p) P.1) y)) := by
  obtain ⟨R,hR,fill⟩ := local_fill p P s hs b
  refine ⟨R,hR,?_⟩
  intro c d x y ac ad hx hy
  by_cases h : c = d
  · subst d
    exact place_upper p P.1 c (localFrame p P s c) x y
  have endpt : s = 0 ∨ s = width p (edgeAt P.1 P.2) := by
    rcases ac with a|a
    · rcases ad with d'|d'
      · exact (h (a.trans d'.symm)).elim
      · exact d'
    · exact a
  let F := fun k z => localFrame p P s k (develop (corners (width p) P.1) z)
  have opp : (0 ≤ (F c x).x ∧ (F d y).x ≤ 0) ∨
      ((F c x).x ≤ 0 ∧ 0 ≤ (F d y).x) := by
    apply signed_opposite h
    rcases endpt with e|e
    · exact .inl ⟨((local_tie p P s c x).1 e).1,((local_tie p P s d y).1 e).1⟩
    · exact .inr ⟨((local_tie p P s c x).2 e).1,((local_tie p P s d y).2 e).1⟩
  obtain ⟨r,near,ry,rx,cost⟩ := split_perpendicular (F c x) (F d y) hx hy
    (local_y p P s c x) (local_y p P s d y) opp
  obtain ⟨k,z,_,ez⟩ := fill r near ry
  have on : LiesOn (2 * (P.2.val : Fin 6) - 1) z ∨ LiesOn (2 * (P.2.val : Fin 6) + 1) z := by
    have hz : (F k z).x = 0 := (congrArg UnitVector.x ez).trans rx
    rcases endpt with e|e
    · exact .inl (((local_tie p P s k z).1 e).2.mp hz)
    · exact .inr (((local_tie p P s k z).2 e).2.mp hz)
  have first := place_upper p P.1 c (localFrame p P s c) x z
  have last := place_upper p P.1 d (localFrame p P s d) z y
  rw [axis_both p P s k z r ez rx c,place_seam_any p P.1 c d z P.2 on] at first
  rw [axis_both p P s k z r ez rx d] at last
  exact (dist_triangle _ _ _).trans ((add_le_add first last).trans cost.le)

#print axioms local_upper
end
end Klein.Hexagonal
