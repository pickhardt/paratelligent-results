import JGPair

/-! # Twists read from the lifts on the gluing annuli

Choose one transverse section per crossing in normalized boundary
charts. The new and old endpoints project to the same marked point.
Integer shifts are read by taking floors of the displacements. For
the quadrilateral routes the starting points are already distinct
because the original tracks are disjoint. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}

open Set
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}

structure Sections (a : Surface l) (c q : Mark.L) (rank : ℕ → ℕ) where
  chart : ℕ → ℝ → ℝ → a.Point
  periodic : ∀ i ∈ c, ∀ t ∈ Icc (0:ℝ) 1, ∀ r : ℝ, ∀ k : ℤ,
    chart i t (r+k) = chart i t r
  lifts : ℕ → ℕ → ℝ → ℝ
  regular : ∀ i ∈ c, ∀ v ∈ q, cross v i = true →
    ContinuousOn (lifts i v) (Icc 0 1) ∧
    (∃ k : ℤ, lifts i v 1 = lifts i v 0 + k) ∧
    ∀ t ∈ Icc (0:ℝ) 1, a.track (rank v) (chart i t (lifts i v t))

namespace Sections
variable (u : Sections a c q rank)

def turns : Matrix := fun t p => ⌊u.lifts p t 1 - u.lifts p t 0⌋

def bands (m : Match a g c q rank) : Bands a c q rank u.turns where
  point := u.chart
  periodic := u.periodic
  old i v _ := u.lifts i v 0
  new := u.lifts
  arcs i hi v hv vi := by
    obtain ⟨h,⟨k,e⟩,track⟩ := u.regular i hi v hv vi
    exact ⟨continuousOn_const,h,rfl,by simp [turns,e],track⟩
  reference := by
    intro i hi v hv w hw ne vi wi _ _ k z
    have t : u.lifts i v 0 = u.lifts i w 0 + k := by linarith
    obtain ⟨r,p⟩ := (u.regular i hi v hv vi).2.2 0 (by simp)
    obtain ⟨s,q'⟩ := (u.regular i hi w hw wi).2.2 0 (by simp)
    rw [t,u.periodic i hi 0 (by simp)] at p
    have sub := (layoutFacts m.layout).2.2.2.1
    have distinct : rank v ≠ rank w := fun e => ne (m.inject (sub hv) (sub hw) e)
    have pos := (a.incidence _ _ distinct).mpr ⟨r,s,p.trans q'.symm⟩
    exact (Nat.ne_of_gt pos) (m.disjoint hv hw)
end Sections

variable (d : Double c) (named : Primitive.Named g c q) (nd : c.Nodup)

def Double.target (t : ℕ) (n : Matrix) :=
  if t ∈ c then d.cuff t else expand d (which (idOf c t)) (offset c t) (n t) c

theorem Double.transport (n : Matrix) (t : ℕ) (ht : t ∈ g) :
    d.target t n = (d.reference named nd).act n t c := by
  let y := d.reference named nd
  have e (p : ℕ) (hp : p ∈ c) : y.y p = d.cuff p := if_pos hp
  have v : layout g c q = true := by
    rcases named with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  rw [Primitive.Reference.action _ v (List.Subset.refl _)]
  unfold target
  suffices h : ∀ s : Mark.L, s.Nodup → s ⊆ c →
      (if t ∈ c then d.cuff t else expand d (which (idOf c t)) (offset c t) (n t) s)
        = Mark.wound y.B n y.y t s from h c nd (List.Subset.refl _)
  intro s uniq sub
  induction s with
  | nil =>
    have a : slide (offset c t) (n t) [] = offset c t := by funext i; simp [slide]
    change _ = d.y t
    simp only [y,expand,a,Double.y]
  | cons p s ih =>
    obtain ⟨hp,hs⟩ := List.cons_subset.mp sub
    obtain ⟨new,ns⟩ := List.nodup_cons.mp uniq
    rw [Mark.wound,← ih ns hs,e _ hp]
    have z : y.B t p = inc c t p := d.incidence named ht hp
    rw [z]
    by_cases h : t ∈ c
    · simp [inc,h]
    · rw [if_neg h,if_neg h,advance d (index_lt named ht h) (valid _) _ hp new,inc,if_neg h]

#print axioms Double.transport
end Weave
end
end Klein.Pants
