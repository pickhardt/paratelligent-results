import ARibbon
import ARecenter
import APlaneCut
import APlan
import MCGeometry

/-! # The primitive surface from data on one covering plane
The supporting relation itself is read from the catalog of regions. -/
namespace Klein.CurveComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 44000
variable {l : ℕ → ℝ} {lam : ℝ}

open Pf Pf.Homology Short

structure Curves (lam : ℝ) (l : ℕ → ℝ) where
  cycles : Cycles l
  form : Weak lam cycles.Point
  area : Spline.Area form
  deck : Pants.Weave.Deck cycles.surface
  anchor : Anchored deck
  frames : Frames anchor
  top : TopologyOn anchor
  cut : ∀ c : L, c.Nodup → cycles.embedded c → Banks top area c
  domains : Catalog cycles
  borders : ∀ i ∈ family, ∀ j ∈ family, ∀ k ∈ family,
    cycles.surface.simple i → cycles.surface.simple j → cycles.surface.simple k →
    ∀ m : Marks cycles i j k, Nonempty (Boundaries domains anchor.sheets m)

def Curves.surface (c : Curves lam l) : SurfaceData lam l c.domains.supports where
  cycles := c.cycles
  form := c.form
  area := c.area
  cut s n e := (c.cut s n e).cut
  domains := c.domains
  supported := rfl
  periods := c.anchor.sheets.periods
  ribbons i hi j hj k hk u v w m :=
    (c.borders i hi j hj k hk u v w m).map (fun b => b.ribbon c.frames.development)

section
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model} {C : Curves lam l}

def Marked (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ Nonempty (Plan C.anchor n m (atlas.C.coord p))

theorem Marked.cuts (h : Marked atlas x C) (mirror : Pants.MirrorLaw atlas) :
    Pants.GeometricCuts atlas x C.cycles := by
  apply Pants.ChartCuts.geometric
  refine ⟨mirror,?_⟩
  intro g c q n rank m
  obtain ⟨p,hp,⟨v⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨v.blueprint⟩⟩

#print axioms Curves.surface
#print axioms Marked.cuts
end
end
end Klein.CurveComparison
