import LGMarked
import LGReverse

/-! # Both orientations from one marked cutting

The six length coordinates are fixed under reflection. The six twist
coordinates are negated. Forgetting the marking here takes values in
the space of isometry classes allowing orientation reversal. -/
namespace Klein.Pants
open Primitive Weave
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 30000
variable {X E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : X} {model : E → X} {l : ℕ → ℝ} {lam : ℝ} {torus : ℕ → ℕ → ℕ → Prop}

def MirrorLaw (atlas : Atlas M K model) : Prop :=
  ∀ p q, atlas.C.coord q = Reverse.coords (atlas.C.coord p) → atlas.forget q = atlas.forget p

structure OrientedCuts (atlas : Atlas M K model) (x : X) (surface : Primitive.Surface l) : Prop where
  mirror : MirrorLaw atlas
  mark : ∀ g c q, Primitive.Named g c q → ∀ rank, Match surface g c q rank →
    ∃ p : M, atlas.forget p = x ∧ Nonempty (Weave.Marked surface g c q rank (atlas.C.coord p))

theorem OrientedCuts.starCuts {atlas : Atlas M K model} {x : X} {a : Primitive.Surface l}
    (h : OrientedCuts atlas x a) : StarCuts atlas x a := by
  intro g c q n rank m z hz
  obtain ⟨p,e,⟨b⟩⟩ := h.mark _ _ _ n rank m
  let v := b.cut n m (atlas.C.valid p)
  rcases hz with rfl|rfl
  · exact ⟨p,e,⟨v⟩⟩
  · have u : Reverse.coords (atlas.C.coord p) ∈ Set.range atlas.C.coord := by
      rw [atlas.C.range]
      exact Reverse.positive (atlas.C.valid p)
    obtain ⟨w,hw⟩ := u
    refine ⟨w,(h.mirror p w hw).trans e,?_⟩
    rw [hw]
    exact ⟨Reverse.cut n v⟩

theorem OrientedCuts.charts {atlas : Atlas M K model} {x : X}
    {u : Primitive.Geometry lam l torus} (h : OrientedCuts atlas x u.surface) :
    u.Charts (atlas.Words x l) := h.starCuts.charts

#print axioms OrientedCuts.charts
end
end Klein.Pants
