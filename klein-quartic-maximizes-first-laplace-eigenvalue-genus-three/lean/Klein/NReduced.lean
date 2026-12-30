import NLevels
import NDirect

/-! # The maximum with the cut surface constructed
The normal coordinates, covering patches and integer potentials of a cut surface are
theorems. A competitor only has to give the pieces of the complement of a system of
disjoint simple closed geodesics, as in the classification of surfaces. -/
namespace Klein.Fuchs
open MeasureTheory Set
open Primitive.Lifted Pants.Weave.Paving
open Stability CellComparison
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 36000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X}

theorem cut_exists {h : GenusThree S} {H : Homology G}
    (pieces : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (Pieces h H c)) :
    ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (CutSurface h H c) :=
  fun c n e => (pieces c n e).map fun P => P.cutSurface e n

/-- The facts cited for the quotient surface, with the cut surface given by its pieces. -/
structure PieceFacts (atlas : Pants.Atlas M K model) (x : X) (h : GenusThree S) (H : Homology G) where
  lam : ℕ → ℝ
  first : lam 0 = h.first G.loops
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  pieces : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (Pieces h H c)
  regions : Regions (planeOf h H (cut_exists pieces))
  torus : ∀ U, regions.curves.domains.genus U = 1 → regions.curves.domains.holes U = 1 →
    Nonempty (TorusGroup H regions.curves.domains U)
  textbook : (∀ i, 3.92932 < l i) → l 18 < 4.19 → Klein.Free regions.curves.domains.supports →
    Textbook atlas x regions.curves

def PieceFacts.facts {atlas : Pants.Atlas M K model} {h : GenusThree S} {H : Homology G} (F : PieceFacts atlas x h H) :
    Facts atlas x h H :=
  ⟨F.lam,F.first,F.ordered,F.sorted,F.crossing,F.selberg,cut_exists F.pieces,F.regions,F.torus,F.textbook⟩

#print axioms PieceFacts.facts
end
end Klein.Fuchs

namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison Fuchs
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000

/-- A competitor given by a Fuchsian group and the pieces of its cut surfaces. -/
def SurfaceAt (P : Chart Parameter) (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p) (S : SurfaceGroup) (_ : Uniform Y S) (l : ℕ → ℝ) (G : Geodesics S l) (h : GenusThree S)
    (H : Homology G) (_ : PieceFacts P.atlas (forget p) h H), Nonempty (Tubes.Sakurai Y (l 0))

theorem SurfaceAt.group {P : Chart Parameter} {Y : Type} [MetricSpace Y] (w : SurfaceAt P Y) : GroupAt P Y := by
  obtain ⟨p,i,S,u,l,G,h,H,F,b⟩ := w
  exact ⟨p,i,S,u,l,G,h,H,F.facts,b⟩

/-- The Klein quartic is the unique maximum of the first eigenvalue among the metric spaces
`Y` that, if their eigenvalue is at least 2.6779329066, are given by a group. -/
theorem Teichmuller.surface_maximum {k : QuarticAnalysis} (t : Teichmuller k) (pairs : NielsenPairs) (inner : NielsenInner)
    {Y : Type} [MetricSpace Y] (w : 2.6779329066 ≤ first Y → SurfaceAt t.chart Y) :
    first Y ≤ first (Glued reference) ∧ (first Y = first (Glued reference) ↔ Nonempty (Y ≃ᵢ Glued reference)) :=
  t.maximum pairs inner fun h => (w h).group

#print axioms Teichmuller.surface_maximum
end
end Klein.Hexagonal.Poisson
