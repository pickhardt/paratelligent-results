import CCurves

/-! # Competitor data with the systole handled separately -/
namespace Klein.CellComparison
open Stability Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 46000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

structure ShortData (atlas : Pants.Atlas M K model) (eig : X → ℝ) (x : X) where
  lam : ℕ → ℝ
  first : lam 0 = eig x
  l : ℕ → ℝ
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  plane : Plane (eig x) l
  regions : Regions plane
  area : letI := plane.area.measurable; plane.anchor.AreaLaw plane.area.μ
  pair : Pairing (C:=plane.cycles.toFamily) plane.area
  limits : letI := plane.area.measurable
           ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback pair (C:=plane.cycles.toFamily) ⟨sys,sorted,plane.frames.volume area,plane.frames.recenter⟩
  torus : ∀ U, regions.curves.domains.genus U = 1 → regions.curves.domains.holes U = 1 →
    Nonempty (TorusData regions.curves.domains U)
  plan : l 18 < 4.19 → Free regions.curves.domains.supports → CurveComparison.Marked atlas x regions.curves


/-- Discard the old Fermi cylinder field. -/
def GeodesicData.short (a : GeodesicData atlas eig x) : ShortData atlas eig x :=
  ⟨a.lam, a.first, a.l, a.ordered, a.sorted, a.crossing, a.selberg,
    a.plane, a.regions, a.area, a.pair, a.limits, a.torus, a.plan⟩

#print axioms GeodesicData.short
end
end Klein.CellComparison
