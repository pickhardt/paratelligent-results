import JGCode
/-! # Dehn twists on the elementary model

For each circuit choose half turns on the cuffs of the tetrahedron.
Coordinates outside the circuit are immaterial. A change by two
on one cuff is a full Dehn twist. The reflection in the doubles
of the right-angled hexagons negates every half turn. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}

abbrev Lift := ℕ → ℤ

def Legal (c : Mark.L) (i : ℕ) (r : Lift) : Prop :=
  ∀ p ∈ c, if i < 4 then Odd (r p) else Even (r p)

def slide (r n : Lift) (s : Mark.L) : Lift :=
  fun p => r p + if p ∈ s then 2*n p else 0

theorem Legal.slide {i : ℕ} {r : Lift} (hr : Legal c i r) (n : Lift) (s : Mark.L) :
    Legal c i (Weave.slide r n s) := by
  intro p hp
  have h := hr p hp
  by_cases v : p ∈ s
  · simp only [Weave.slide,v,if_true]
    by_cases e : i < 4 <;> simp only [e,if_true,if_false] at h ⊢
    · obtain ⟨k,e⟩ := h
      exact ⟨k+n p,by omega⟩
    · obtain ⟨k,e⟩ := h
      exact ⟨k+n p,by omega⟩
  · simpa [Weave.slide,v] using h

theorem valid (t : ℕ) : Legal c (which (idOf c t)) (offset c t) := by
  intro p _
  unfold which offset
  by_cases h : idOf c t < 12
  · simp only [if_pos h,if_pos (show idOf c t / 3 < 4 by omega)]
    split
    · exact ⟨0,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
  · simp only [if_neg h,if_neg (show ¬(idOf c t - 8 < 4) by omega)]
    exact ⟨0,rfl⟩

structure Double (c : Mark.L) where
  cuff : ℕ → Coordinates
  loop : ℕ → Lift → Coordinates
  disjoint : ∀ i ∈ c, ∀ j ∈ c, form (cuff i) (cuff j) = 0
  read : ∀ i < 7, ∀ r, Legal c i r → ∀ p ∈ c, form (loop i r) (cuff p) = flow c i p
  same : ∀ i < 7, ∀ r s : Lift, (∀ p ∈ c, r p = s p) → loop i r = loop i s
  deck : ∀ i < 7, ∀ r, Legal c i r → ∀ p ∈ c, ∀ k : ℤ,
    loop i (Function.update r p (r p+2*k)) = loop i r - (k*flow c i p) • cuff p
  mirror : Coordinates →+ Coordinates
  anti : ∀ x y, form (mirror x) (mirror y) = -form x y
  reverse : ∀ i < 7, ∀ r, Legal c i r → mirror (loop i r) = loop i (-r)

def expand (d : Double c) (i : ℕ) (r n : Lift) (s : Mark.L) :=
  d.loop i (slide r n s)

theorem advance (d : Double c) {i : ℕ} (hi : i < 7) {r : Lift} (ok : Legal c i r)
    (n : Lift) {s : Mark.L} {p : ℕ} (hp : p ∈ c) (new : p ∉ s) :
    expand d i r n (p::s) = expand d i r n s - (n p*flow c i p) • d.cuff p := by
  have e : slide r n (p::s) =
      Function.update (slide r n s) p (slide r n s p+2*n p) := by
    funext j
    by_cases eq : j = p
    · subst j; simp [slide,new]
    · simp [slide,eq]
  rw [expand,e,d.deck i hi _ (ok.slide n s) p hp]
  rfl

theorem index_lt (named : Primitive.Named g c q) {t : ℕ} (t₀ : t ∈ g) (tc : t ∉ c) :
    which (idOf c t) < 7 := by
  have h := (verify named).2.2.1 t t₀ tc
  unfold which
  split <;> omega

theorem flip (d : Double c) {i : ℕ} (hi : i < 7) {r : Lift} (ok : Legal c i r) :
    d.mirror (d.loop i r) = expand d i r (-r) c := by
  rw [d.reverse i hi _ ok]
  apply d.same i hi
  intro p hp
  simp only [Pi.neg_apply,slide,if_pos hp]
  ring

#print axioms advance
end Weave
end
end Klein.Pants
