import BSurface
import ACompetitor

/-! # The lifted and cellular data for one competitor -/
namespace Klein.CellComparison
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
  plane : Plane (eig x) l
  regions : Regions plane
  normal : Sys.Normal plane.area (l 0)
  area : @Spline.Deck.Patches.Volume l plane.cycles.toCover plane.area.measurable plane.area.μ
  center : Recenter plane.cycles.toFamily
  pair : Pairing (C:=plane.cycles.toFamily) plane.area
  limits : letI := plane.area.measurable
           ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback pair (C:=plane.cycles.toFamily) ⟨sys,sorted,area,center⟩
  torus : ∀ U, regions.curves.domains.genus U = 1 → regions.curves.domains.holes U = 1 →
    Nonempty (TorusData regions.curves.domains U)
  plan : l 18 < 4.19 → Free regions.curves.domains.supports → CurveComparison.Marked atlas x regions.curves


def Competitor.previous (c : Competitor atlas eig x) :
    CurveComparison.Competitor atlas eig x where
  lam := c.lam
  first := c.first
  l := c.l
  ordered := c.ordered
  sorted := c.sorted
  crossing := c.crossing
  selberg := c.selberg
  curves := c.regions.curves
  normal := c.normal
  area := c.area
  center := c.center
  pair := c.pair
  limits := c.limits
  torus := c.torus
  plan := c.plan

#print axioms Competitor.previous
end
end Klein.CellComparison
