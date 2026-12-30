import BTransverse

namespace Klein.CellComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving Pf Pf.Homology Short Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! Simultaneous straightening. The two sides of a lifted circle are
closed connected subsets of the upper sheet. The two sides may meet
along the circle, so work with their intersection as the separating set. -/
variable {l : ℕ → ℝ} {C : Cycles l} {D : Pants.Weave.Deck C.surface}
    {a : Anchored D} {i j : ℕ} {r s : ℝ}

variable {J : Frames a} {P Q : Set C.Point}

structure Wall (J : Frames a) (i : ℕ) (P : Set C.Point) where
  side : Bool → Set Space
  closed : ∀ b, IsClosed (side b)
  conn : ∀ b, IsPreconnected (side b)
  cover : {u | upper u} = side true ∪ side false
  edge : IsPreconnected (side true ∩ side false)
  projects : ∀ p ∈ side true ∩ side false, C.proj a.origin p ∈ P
  width : ℝ
  far : ∀ p, upper p → ∀ b : Bool, (if b then width < J.height i p else J.height i p < -width) →
    p ∉ side (!b)

namespace Wall
variable (u : Wall J i P) (v : Wall J j Q)

theorem above (b : Bool) {p : Space} (h : p ∈ u.side b) : upper p := by
  change p ∈ {u | upper u}
  rw [u.cover]
  cases b
  · exact Or.inr h
  · exact Or.inl h

theorem one_side {S : Set Space} (c : IsPreconnected S) (h : ∀ p ∈ S, upper p)
    (away : ∀ p ∈ S, p ∉ u.side true ∩ u.side false) :
    ∃ b, S ⊆ u.side b := by
  have k : S ⊆ u.side true ∪ u.side false := by rw [←u.cover]; exact h
  have t : S ∩ (u.side true ∩ u.side false) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun ⟨p,e⟩ => away p e.1 e.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp c _ _ (u.closed true) (u.closed false) k t with e|e
  · exact ⟨true,e⟩
  · exact ⟨false,e⟩

theorem sector (d : Disjoint P Q) (g : D.Γ) :
    ∃ b c, ∀ p, upper p → p ∈ u.side b ∨ (J.T g).L p ∈ v.side c := by
  let T := (J.T g).L
  obtain ⟨c,q⟩ := v.one_side (u.edge.image T T.continuous.continuousOn)
    (by rintro _ ⟨p,h,rfl⟩;exact ((J.T g).time _).mpr (u.above true h.1))
    (by
      rintro _ ⟨p,h,rfl⟩ e
      have m := v.projects _ e
      rw [show T = (J.T g).L from rfl,J.over _ _ (u.above true h.1)] at m
      exact disjoint_left.mp d (u.projects p h) m)
  have n : ∀ p ∈ T.symm '' v.side (!c), p ∉ u.side true ∩ u.side false := by
    rintro _ ⟨p,h,rfl⟩ e
    have r := q (mem_image_of_mem T e)
    rw [T.apply_symm_apply] at r
    have f : p ∈ v.side true ∩ v.side false := by cases c <;> simp_all only [Bool.not_true,Bool.not_false,mem_inter_iff,and_self]
    have w := v.projects _ f
    have a' := J.over g (T.symm p) (u.above true e.1)
    change C.proj a.origin (T (T.symm p)) = _ at a'
    rw [T.apply_symm_apply] at a'
    rw [a'] at w
    exact disjoint_left.mp d (u.projects _ e) w
  obtain ⟨b,y⟩ := u.one_side ((v.conn (!c)).image T.symm T.symm.continuous.continuousOn)
    (by
      rintro _ ⟨p,h,rfl⟩
      apply ((J.T g).time _).mp
      change upper (T (T.symm p))
      rw [T.apply_symm_apply]
      exact v.above _ h) n
  refine ⟨b,c,fun p hp => ?_⟩
  have f : T p ∈ v.side true ∪ v.side false := by rw [←v.cover];exact ((J.T g).time _).mpr hp
  by_cases h : T p ∈ v.side c
  · exact Or.inr h
  have l : T p ∈ v.side (!c) := by cases c <;> simp_all only [Bool.not_true,Bool.not_false,mem_union,not_false_eq_true,false_or,or_false]
  exact Or.inl (y ⟨T p,l,T.symm_apply_apply _⟩)
end Wall
end
end Klein.CellComparison
