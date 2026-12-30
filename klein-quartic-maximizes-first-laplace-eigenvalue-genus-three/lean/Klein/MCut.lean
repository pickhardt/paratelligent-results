import MReflect

/-! # Local data for one tetrahedral cut
All homotopies are on the quotient surface. Different transverse arcs
need no prescribed relationship. The two legs meeting at a template
corner share that corner's motion under reflection. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {J : Frames a} {n : Primitive.Named g c q}
    {m : Match C.surface g c q rank} {x : Point}

structure CutOn (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  template : Template D
  panels : ∀ j : Fin 7, Panels (template.connector n m) x (Strip.index j)
  reflection : LocalReflection J (template.connector n m)
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  slide : ∀ t ∈ g, t ∉ c → ∀ k ∈ itineraryOf c t,
    Sliding J (template.connector n m) t (template.reversal * directions n m t) k

def CutOn.develop (L : CutOn J n m x) : DevelopmentOn a n m x where
  template := L.template
  panels := L.panels
  mirror := L.reflection.words n
  lengths := L.lengths
  place t ht tc k hk := (L.slide t ht tc k hk).place

def CutOn.words (L : CutOn J n m x) (sys : ∀ k, 3.92932 < l k)
    (short : ∀ k < 19, l k < 4.19) : PantsWords D n m x :=
  L.develop.normal J sys short

#print axioms CutOn.words
end Joint
end
end Klein.Pants.Weave.Paving

namespace Klein.CurveComparison
open Primitive Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}
    {l : ℕ → ℝ} {lam : ℝ} {C : Curves lam l}

def CutCharts (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ Nonempty (Joint.CutOn C.frames n m (atlas.C.coord p))

theorem CutCharts.placed (h : CutCharts atlas x C) : LocallyPlaced atlas x C := by
  intro g c q n rank m
  obtain ⟨p,hp,⟨z⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨z.develop⟩⟩

theorem CutCharts.normal (h : CutCharts atlas x C) (sys : ∀ k, 3.92932 < l k)
    (short : ∀ k < 19, l k < 4.19) : MarkedNormalForm atlas x C :=
  h.placed.normal sys short

#print axioms CutCharts.normal
end
end Klein.CurveComparison
