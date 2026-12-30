import HHMark
/-! # The two drawings of the annular strands

The reference and transported arcs are normalized to start at identical
lifts. Their final endpoints differ by integral turns. Disjointness
on the original surface prevents a change of order in the strip.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open Mark Set
variable {l : ℕ → ℝ} {a : Surface l} {g c q : L} {rank : ℕ → ℕ} {n : Matrix}

/-- The annulus parameter t ranges from zero to one. For each cuff and
route, old and new give angular coordinates in the universal cover. -/
structure Bands (a : Surface l) (c q : L) (rank : ℕ → ℕ) (n : Matrix) where
  point : ℕ → ℝ → ℝ → a.Point
  periodic : ∀ i ∈ c, ∀ t ∈ Icc (0:ℝ) 1, ∀ r : ℝ, ∀ k : ℤ,
    point i t (r+k) = point i t r
  old : ℕ → ℕ → ℝ → ℝ
  new : ℕ → ℕ → ℝ → ℝ
  arcs : ∀ i ∈ c, ∀ v ∈ q, cross v i = true →
    ContinuousOn (old i v) (Icc 0 1) ∧ ContinuousOn (new i v) (Icc 0 1) ∧
    new i v 0 = old i v 0 ∧ new i v 1 = old i v 1 + n v i ∧
    ∀ t ∈ Icc (0:ℝ) 1, a.track (rank v) (point i t (new i v t))
  reference : ∀ i ∈ c, ∀ v ∈ q, ∀ w ∈ q, v ≠ w → cross v i = true → cross w i = true →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ k : ℤ, old i v t - old i w t ≠ k

private theorem periodGap {f : ℝ → ℝ} (cont : ContinuousOn f (Icc 0 1))
    (avoid : ∀ t ∈ Icc (0:ℝ) 1, ∀ k : ℤ, f t ≠ k) (h : ℤ) (he : h = ⌊f 0⌋) :
    0 < f 0 - h ∧ f 0 - h < 1 ∧ 0 < f 1 - h ∧ f 1 - h < 1 := by
  subst h
  have u : (⌊f 0⌋:ℝ) < f 0 :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (avoid 0 (by simp) _))
  have v := Int.lt_floor_add_one (f 0)
  refine ⟨by linarith,by linarith,?_,?_⟩
  · by_contra! ne
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
      cont (show (⌊f 0⌋:ℝ) ∈ Icc (f 1) (f 0) from ⟨by linarith,u.le⟩)
    exact avoid t ht _ e
  · by_contra! ne
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      cont (show (⌊f 0⌋:ℝ)+1 ∈ Icc (f 0) (f 1) from ⟨v.le,by linarith⟩)
    exact avoid t ht (⌊f 0⌋+1) (by simpa using e)

theorem Bands.strip (b : Bands a c q rank n) (m : Match a g c q rank)
    (i) (hi : i ∈ c) (v) (hv : v ∈ q) (w) (hw : w ∈ q)
    (ne : v ≠ w) (vi : cross v i = true) (wi : cross w i = true) :
    Strands (n v i) (n w i) := by
  obtain ⟨ov,nv,v0,v1,pv⟩ := b.arcs i hi v hv vi
  obtain ⟨ow,nw,w0,w1,pw⟩ := b.arcs i hi w hw wi
  let k := ⌊b.old i v 0 - b.old i w 0⌋
  obtain ⟨u,f,g',h⟩ := periodGap (ov.sub ow) (b.reference i hi v hv w hw ne vi wi) k rfl
  refine ⟨b.new i w,fun t => b.new i v t - k,b.old i v 1 - b.old i w 1 - k,
    nw,nv.sub continuousOn_const,?_,?_,g',h,?_,?_⟩
  · dsimp only;rw [v0,w0,sub_right_comm];exact u
  · dsimp only;rw [v0,w0,sub_right_comm];exact f
  · dsimp only;rw [v1,w1];ring
  · intro t ht z e
    dsimp only at e
    have add : b.new i v t = b.new i w t + (↑(z+k):ℝ) := by push_cast;linarith
    obtain ⟨r,p⟩ := pv t ht
    obtain ⟨s,q'⟩ := pw t ht
    rw [add,b.periodic i hi t ht] at p
    have sub := (layoutFacts m.layout).2.2.2.1
    have distinct : rank v ≠ rank w := fun e => ne (m.inject (sub hv) (sub hw) e)
    have pos := (a.incidence _ _ distinct).mpr ⟨r,s,p.trans q'.symm⟩
    exact (Nat.ne_of_gt pos) (m.disjoint hv hw)

#print axioms Bands.strip
end
end Klein.Primitive
