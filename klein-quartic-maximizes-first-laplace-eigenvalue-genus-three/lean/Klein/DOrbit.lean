import DLabel
import DSide

/-! No zero-cost chain can displace a developed point on its original sheet. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

structure Tracks (p : Marking) (x y : Raw) : Prop where
  labels : ∀ i r, Located p i r x ↔ Located p i r y
  moves : view p x = view p y ∨ ∃ i r, Located p i r x

variable {p : Marking} {x y z : Raw}

theorem Tracks.refl (p : Marking) (x : Raw) : Tracks p x x :=
  ⟨fun _ _ => Iff.rfl,.inl rfl⟩

theorem Tracks.symm (h : Tracks p x y) : Tracks p y x := by
  refine ⟨fun i r => (h.labels i r).symm,?_⟩
  rcases h.moves with a|⟨i,r,k⟩
  · exact .inl a.symm
  · exact .inr ⟨i,r,(h.labels i r).mp k⟩

theorem Tracks.trans (h : Tracks p x y) (k : Tracks p y z) : Tracks p x z := by
  refine ⟨fun i r => (h.labels i r).trans (k.labels i r),?_⟩
  rcases h.moves with a|a
  · rcases k.moves with b|⟨i,r,e⟩
    · exact .inl (a.trans b)
    · exact .inr ⟨i,r,(h.labels i r).mpr e⟩
  · exact .inr a

theorem tracks_leg {a : ℝ} (h : (net p).leg x y a) (ha : a = 0) : Tracks p x y := by
  change Leg (width p) (shift p) _ _ _ at h
  cases h with
  | inside v b x y =>
    by_cases hx : OnSide x
    · have he := side_unique (width_pos p _) (width_pos p _) (width_pos p _) hx ha
      subst y
      exact .refl _ _
    by_cases hy : OnSide y
    · have k : chordCost (corners (width p) v) y x = 0 := by
        rw [chord_dist,dist_comm,← chord_dist,ha]
      exact (hx (side_unique (width_pos p _) (width_pos p _) (width_pos p _) hy k ▸ hy)).elim
    refine ⟨?_,.inl (dist_eq_zero.mp ((chord_dist _ _ _).symm.trans ha))⟩
    intro i r
    constructor
    · rintro ⟨e,c,s,_,h,_⟩
      have hw := (Prod.mk.inj (Prod.mk.inj h).2).2
      exact (hx (hw.symm ▸ rim_onSide _ _ _)).elim
    · rintro ⟨e,c,s,_,h,_⟩
      have hw := (Prod.mk.inj (Prod.mk.inj h).2).2
      exact (hy (hw.symm ▸ rim_onSide _ _ _)).elim
  | seam v b j t =>
    refine ⟨fun _ _ => ⟨locate_seam,fun k => ?_⟩,.inl rfl⟩
    simpa only [Bool.not_not] using locate_seam k
  | stitch i b c s t a =>
    refine ⟨fun _ _ => locate_stitch a,.inr ⟨i,signed b s,true,b,s,a.1,rfl,0,?_⟩⟩
    simp [tick]

theorem tracks_chain {a : ℝ} (h : Chain (net p).leg x y a) (ha : a = 0) : Tracks p x y := by
  induction h with
  | stay => exact .refl _ _
  | one l => exact tracks_leg l ha
  | back _ ih => exact (ih ha).symm
  | join u v ih ik =>
    have hu := (net p).bounded _ _ u
    have hv := (net p).bounded _ _ v
    exact (ih (by linarith only [hu,hv,ha])).trans (ik (by linarith only [hu,hv,ha]))

theorem free_view (h : Free p x y) (hs : sheet x = sheet y) : view p x = view p y := by
  have a := tracks_chain h rfl
  rcases a.moves with b|⟨i,r,k⟩
  · exact b
  · exact congrArg _ (locate_unique k ((a.labels i r).mp k) hs)

#print axioms free_view
end
end Klein.Hexagonal
