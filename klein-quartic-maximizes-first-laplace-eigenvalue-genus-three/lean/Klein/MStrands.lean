import StripJoin
import MTransit

/-! # From actual pant-side traces to one twist for every cuff

The deck displacement along each of two quadrilaterals fixes the
translation required to join its half-strands. Since the actual curves
are disjoint, the two joined paths must give the same integer. -/
namespace Klein.Pants.Weave.Paving.Joint.Transit
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}
  {t w p : ℕ} {chart : ℝ → ℝ → C.Point} {δ : ℝ}

def QuadFacts (c q : Mark.L) : Prop :=
  ∀ t ∈ q, t ∉ c ∧ 4 ≤ (circuitOf c t).val ∧
    ∀ w ∈ q, t ≠ w → (circuitOf c w).val ≠ (circuitOf c t).val

instance (c q : Mark.L) : Decidable (QuadFacts c q) := by unfold QuadFacts; infer_instance

theorem quads (n : Primitive.Named g c q) : QuadFacts c q := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- The chart is common to both arcs. The two sides of each individual
arc are based at the perpendicular feet in their respective pants. -/
abbrev Sides (v : Transit a B t) (p : ℕ) (chart : ℝ → ℝ → C.Point) (δ : ℝ) :=
  StripOrder.Halves chart (C.path (rank t)) δ (Rim.entry c (circuitOf c t) p)
    (hand B t p) (v.before p) (v.after p) (l (rank p))

theorem shift (v : Transit a B t) (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (ht : t ∈ q) (hp : p ∈ itineraryOf c t) :
    (v.turn p : ℝ) = (hand B t p : ℝ) * (v.before p - v.after p) / l (rank p) :=
  (eq_div_iff (C.positiveLength _).ne').mpr
    (v.displacement J n m ((layoutFacts m.layout).2.2.2.1 ht) ((quads n _ ht).1) hp).symm

theorem sameTurn {v : Transit a B t} {z : Transit a B w} (J : Frames a)
    (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (ht : t ∈ q) (hw : w ∈ q) (ne : t ≠ w)
    (hp : p ∈ itineraryOf c t) (hp' : p ∈ itineraryOf c w)
    (A : v.Sides p chart δ) (B' : z.Sides p chart δ) :
    v.turn p = z.turn p := by
  apply A.common B' _ _ (v.shift J n m ht hp) (z.shift J n m hw hp')
  · intro s r e
    have qg := (layoutFacts m.layout).2.2.2.1
    have d : rank t ≠ rank w := fun h => ne (m.inject (qg ht) (qg hw) h)
    have h := (C.surface.incidence _ _ d).mpr ⟨s,r,e⟩
    exact (Nat.ne_of_gt h) (m.disjoint ht hw)
  · exact Rim.different n (circuitOf c t).isLt hp (circuitOf c w).isLt
      (quads n _ ht).2.1 (quads n _ hw).2.1 ((quads n _ ht).2.2 w hw ne) hp'

theorem commonTurns (J : Frames a) (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (V : ∀ t ∈ q, Transit a B t) (charts : ℕ → ℝ → ℝ → C.Point) (shifts : ℕ → ℝ)
    (sides : ∀ t, ∀ ht : t ∈ q, ∀ p ∈ itineraryOf c t,
      Nonempty ((V t ht).Sides p (charts p) (shifts p))) :
    ∃ k : Lift, ∀ t, ∀ ht : t ∈ q, ∀ p ∈ itineraryOf c t, (V t ht).turn p = k p := by
  have one (p : ℕ) : ∃ d : ℤ, ∀ t, ∀ ht : t ∈ q, p ∈ itineraryOf c t → (V t ht).turn p = d := by
    by_cases e : ∃ w ∈ q, p ∈ itineraryOf c w
    · obtain ⟨w,hw,hp'⟩ := e
      refine ⟨(V w hw).turn p,?_⟩
      intro t ht hp
      by_cases h : t = w
      · subst t
        rfl
      obtain ⟨A⟩ := sides t ht p hp
      obtain ⟨B'⟩ := sides w hw p hp'
      exact sameTurn J n m ht hw h hp hp' A B'
    · exact ⟨0,fun t ht hp => (e ⟨t,ht,hp⟩).elim⟩
  exact ⟨fun p => Classical.choose (one p),fun t ht p hp => Classical.choose_spec (one p) t ht hp⟩

#print axioms shift
#print axioms sameTurn
#print axioms commonTurns
end
end Klein.Pants.Weave.Paving.Joint.Transit
