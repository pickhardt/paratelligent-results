import DInterior
import DSeam
import DCircle

/-! # Reduction to the six marked cuffs

Every vertex lies on a cuff. The other points are either off all sides
or on a unique seam, where reflection gives an isometric ball. -/
namespace Klein.Hexagonal
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem tile_cases (x : Hull) :
    (¬ OnSide x) ∨
    (∃ j : Fin 3, LiesOn (2*(j.val : Fin 6)+1) x ∧
      ∀ k, k ≠ (2*(j.val : Fin 6)+1) → ¬ LiesOn k x) ∨
    ∃ j : Fin 3, LiesOn (2*(j.val : Fin 6)) x := by
  by_cases h : OnSide x
  case neg => exact .inl h
  by_cases u : ∃ j : Fin 3, LiesOn (2*(j.val : Fin 6)) x
  · exact .inr (.inr u)
  have all : ∀ i : Fin 6, (∃ j : Fin 3, i = 2*(j.val : Fin 6)) ∨
      (∃ j : Fin 3, i = 2*(j.val : Fin 6)+1) := by decide
  have odd (i : Fin 6) (hi : LiesOn i x) : ∃ j : Fin 3, i = 2*(j.val : Fin 6)+1 := by
    rcases all i with ⟨j,rfl⟩|k
    · exact (u ⟨j,hi⟩).elim
    exact k
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,rfl⟩ := odd i hi
  refine .inr (.inl ⟨j,hi,?_⟩)
  intro k ne hk
  obtain ⟨l,rfl⟩ := odd k hk
  have ex : ∃ m, x.val m ≠ 0 := by
    by_contra! zero
    have sum := x.property.2
    simp [zero] at sum
  obtain ⟨m,hm⟩ := ex
  have disjoint : ∀ j l : Fin 3, ∀ m : Fin 6,
      let i := 2*(j.val : Fin 6)+1
      let k := 2*(l.val : Fin 6)+1
      (m = i ∨ m = i+1) → (m = k ∨ m = k+1) → k = i := by decide
  exact ne (disjoint j l m (hi.index hm) (hk.index hm))

theorem on_cuff {p : Marking} {z : Glued p} (h : z ∈ ⋃ i, range (cuffCircle p i true)) :
    ∃ i b s, s ∈ Icc 0 (width p i) ∧ (net p).point (bank (origin i) b (width p i) s) = z := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨t,rfl⟩ := hi
  obtain ⟨c,u,hu,_,k⟩ := cuffCircle_rep p i true t
  exact ⟨i,c,u,hu,k.symm⟩

theorem off_cuff_chart (p : Marking) (z : Glued p)
    (h : z ∉ ⋃ i, range (cuffCircle p i true)) : HyperbolicAt z := by
  revert h
  refine Quotient.inductionOn z ?_
  rintro ⟨v,b,x⟩ h
  rcases tile_cases x with a|⟨j,hj,off⟩|⟨j,hj⟩
  · exact interior_chart p v b x a
  · exact seam_chart p v b x j hj off
  obtain ⟨i,hi,_⟩ := uses (v,j)
  have et : ∃ e, (v,j) = terminal i e := hi.elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e⟩)
  obtain ⟨e,u⟩ := et
  obtain ⟨s,hs,rfl⟩ := hj.rim (width_pos p i)
  have a : (net p).point (v,b,rim j (width p i) s) = cuffBank p i e b s :=
    congrArg (fun P => (net p).point (bank P b (width p i) s)) u
  apply False.elim
  apply h
  refine mem_iUnion.mpr ⟨i,?_⟩
  change (net p).point (v,b,rim j (width p i) s) ∈ range (cuffCircle p i true)
  rw [a]
  have w : cuffBank p i e b s ∈ range (cuffCircle p i e) :=
    ⟨_,cuffCircle_signed p i e b hs⟩
  cases e
  · rwa [cuffCircle_same_image]
  · exact w

theorem hyperbolic_of_cuff (p : Marking)
    (h : ∀ i b s, s ∈ Icc 0 (width p i) → HyperbolicAt (cuffBank p i true b s)) :
    ∀ z : Glued p, HyperbolicAt z := by
  intro z
  by_cases k : z ∈ ⋃ i, range (cuffCircle p i true)
  · obtain ⟨i,b,s,hs,rfl⟩ := on_cuff k
    exact h i b s hs
  exact off_cuff_chart p z k

#print axioms off_cuff_chart
end
end Klein.Hexagonal
