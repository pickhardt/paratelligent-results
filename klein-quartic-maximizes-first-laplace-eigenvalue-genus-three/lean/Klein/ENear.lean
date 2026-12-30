import ERead

/-! # Stability of the unsigned seam-foot test

Each unsigned offset can be corrected to the nearer of the two signed
offsets by changing the corresponding twist by at most the input error.
The widths stay fixed, so the exact residue calculation applies unchanged.
-/
namespace Klein.Hexagonal.KleinMap
open Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

def NearReads (p : Marking) (k : Fin 6 → Code) (δ : Fin 6 → ℝ) : Prop :=
  ∀ i, ∃ n : ℤ, shift p i = (digit (k i) : ℝ)*scale + n*(8*scale) + δ i

structure NearFoot (p : Marking) (ε : ℝ) : Prop where
  hw : ∀ i, width p i = 4*scale
  foot : ∀ i, ∃ s t : ℝ, (s = 0 ∨ s = width p i) ∧ (t = 0 ∨ t = width p i) ∧
    ∃ n : ℤ, |(|shift p i - s - t - n*(2*width p i)| - scale)| ≤ ε

private theorem correct_offset {x ε : ℝ} (h : |(|x| - scale)| ≤ ε) :
    ∃ d : ℝ, |d| ≤ ε ∧ |x - d| = scale := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    exact ⟨x - scale,h,by rw [sub_sub_cancel,abs_of_pos scale_pos]⟩
  · rw [abs_of_nonpos hx] at h
    refine ⟨x + scale,?_,?_⟩
    · rwa [show -x - scale = -(x + scale) by ring,abs_neg] at h
    · rw [show x - (x + scale) = -scale by ring,abs_neg,abs_of_pos scale_pos]

theorem NearFoot.correct {p : Marking} {ε : ℝ} (h : NearFoot p ε) :
    ∃ q : Marking, FootData q ∧ width q = width p ∧ ∀ i, |shift p i - shift q i| ≤ ε := by
  choose s t hs ht he using h.foot
  choose n hn using he
  choose δ hδ hsign using fun i => correct_offset (hn i)
  let q : Marking := ⟨fun i => if i.val < 6 then p.val i
      else p.val i - δ ⟨i.val - 6,by omega⟩, by
    intro i hi
    simpa only [if_pos hi] using p.property i hi⟩
  have w : width q = width p := by
    funext i
    simp only [width,q,if_pos (show (cuff i.val).val < 6 from Nat.mod_lt _ (by decide))]
  have u (i : Fin 6) : shift q i = shift p i - δ i := by
    simp [shift,twist,q,Nat.mod_eq_of_lt i.isLt]
  refine ⟨q,⟨by rw [w]; exact h.hw,?_⟩,w,?_⟩
  · intro i
    rw [w,u]
    refine ⟨s i,t i,hs i,ht i,n i,?_⟩
    convert hsign i using 2
    ring
  · intro i
    rw [u,sub_sub_cancel]
    exact hδ i

theorem NearFoot.reads {p : Marking} {ε : ℝ} (h : NearFoot p ε) :
    ∃ k δ, NearReads p k δ ∧ ∀ i, |δ i| ≤ ε := by
  obtain ⟨q,f,_,b⟩ := h.correct
  obtain ⟨k,hk⟩ := f.reads
  refine ⟨k,fun i => shift p i - shift q i,?_,b⟩
  intro i
  obtain ⟨n,e⟩ := hk i
  exact ⟨n, by rw [← e,add_sub_cancel]⟩

def NearCoherent (p : Marking) (ε : ℝ) : Prop :=
  ∃ t : ℝ, (t = scale ∨ t = -scale) ∧ ∀ i, ∃ n : ℤ, |shift p i - t - n*(8*scale)| ≤ ε

theorem near_coherent {p : Marking} {ε : ℝ} {k : Fin 6 → Code} {δ : Fin 6 → ℝ}
    (hr : NearReads p k δ) (he : ∀ i, |δ i| ≤ ε)
    (hk : (∀ i, k i = 0) ∨ (∀ i, k i = 3)) : NearCoherent p ε := by
  rcases hk with hk | hk
  · refine ⟨scale,Or.inl rfl,?_⟩
    intro i
    obtain ⟨n,e⟩ := hr i
    refine ⟨n,?_⟩
    convert he i using 2
    rw [e,hk i,show digit 0 = 1 by decide,Int.cast_one]
    ring
  · refine ⟨-scale,Or.inr rfl,?_⟩
    intro i
    obtain ⟨n,e⟩ := hr i
    refine ⟨n+1,?_⟩
    convert he i using 2
    rw [e,hk i,show digit 3 = 7 by decide,Int.cast_ofNat,Int.cast_add,Int.cast_one]
    ring

#print axioms NearFoot.correct
#print axioms NearFoot.reads
#print axioms near_coherent

end
end Klein.Hexagonal.KleinMap
