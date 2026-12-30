import ACurves
import AMark
import NGreen

/-! # The data needed on a high-eigenvalue competitor
No torus predicate, marked triple identities, paths in the dual graph,
or developments of triangular disks are fields of this record. -/
namespace Klein.CurveComparison
open Stability Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 46000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

structure Competitor (atlas : Pants.Atlas M K model) (eig : X → ℝ) (x : X) where
  lam : ℕ → ℝ
  first : lam 0 = eig x
  l : ℕ → ℝ
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  curves : Curves (eig x) l
  normal : Sys.Normal curves.area (l 0)
  area : @Spline.Deck.Patches.Volume l curves.cycles.toCover curves.area.measurable curves.area.μ
  center : Recenter curves.cycles.toFamily
  pair : Pairing (C:=curves.cycles.toFamily) curves.area
  limits : letI := curves.area.measurable
           ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback pair (C:=curves.cycles.toFamily) ⟨sys,sorted,area,center⟩
  torus : ∀ U, curves.domains.genus U = 1 → curves.domains.holes U = 1 →
    Nonempty (TorusData curves.domains U)
  plan : l 18 < 4.19 → Free curves.domains.supports → Marked atlas x curves

def Competitor.restrictions (c : Competitor atlas eig x) (mirror : Pants.MirrorLaw atlas) :
    SpectralSurface.WithRestrictions atlas eig x where
  lam := c.lam
  first := c.first
  l := c.l
  torus := c.curves.domains.supports
  ordered := c.ordered
  sorted := c.sorted
  crossing := c.crossing
  selberg := c.selberg
  raw := c.curves.surface
  normal := c.normal
  area := c.area
  center := c.center
  pair := c.pair
  limits := c.limits
  marking U g h := (c.torus U g h).map TorusData.marking
  cut a b := (c.plan a b).cuts mirror

#print axioms Competitor.restrictions
end
end Klein.CurveComparison
