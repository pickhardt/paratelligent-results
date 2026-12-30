import BCompetitor
import CRRecenter
import CRVolume
import CNFermi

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

structure GeodesicData (atlas : Pants.Atlas M K model) (eig : X → ℝ) (x : X) where
  lam : ℕ → ℝ
  first : lam 0 = eig x
  l : ℕ → ℝ
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  plane : Plane (eig x) l
  regions : Regions plane
  normal : Sys.GeodesicFermi plane.area (l 0)
  area : letI := plane.area.measurable; plane.anchor.AreaLaw plane.area.μ
  pair : Pairing (C:=plane.cycles.toFamily) plane.area
  limits : letI := plane.area.measurable
           ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback pair (C:=plane.cycles.toFamily) ⟨sys,sorted,plane.frames.volume area,plane.frames.recenter⟩
  torus : ∀ U, regions.curves.domains.genus U = 1 → regions.curves.domains.holes U = 1 →
    Nonempty (TorusData regions.curves.domains U)
  plan : l 18 < 4.19 → Free regions.curves.domains.supports → CurveComparison.Marked atlas x regions.curves


def GeodesicData.previous (c : GeodesicData atlas eig x) :
    Competitor atlas eig x where
  lam := c.lam
  first := c.first
  l := c.l
  ordered := c.ordered
  sorted := c.sorted
  crossing := c.crossing
  selberg := c.selberg
  plane := c.plane
  regions := c.regions
  normal := c.normal.normal
  area := by
    letI := c.plane.area.measurable
    exact c.plane.frames.volume c.area
  center := c.plane.frames.recenter
  pair := c.pair
  limits := c.limits
  torus := c.torus
  plan := c.plan

#print axioms GeodesicData.previous
end
end Klein.CellComparison
