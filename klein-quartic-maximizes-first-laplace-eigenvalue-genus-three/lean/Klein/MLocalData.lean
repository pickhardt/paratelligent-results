import MDevelopment
import PVNormal

/-! Transfer the systolic lower bound and nineteenth-length cutoff
to every labelled competitor in the short branch. -/
namespace Klein.CellComparison
open Stability Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 46000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

structure PlacementData (atlas : Pants.Atlas M K model) (eig : X → ℝ) (x : X) where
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
  place : (∀ i, 3.92932 < l i) → l 18 < 4.19 → Free regions.curves.domains.supports →
    CurveComparison.LocallyPlaced atlas x regions.curves

def PlacementData.normal (a : PlacementData atlas eig x) (sys : 3.92932 < a.l 0) :
    NormalData atlas eig x := by
  have lower : ∀ i, 3.92932 < a.l i := fun i => sys.trans_le (a.sorted (Nat.zero_le i))
  exact ⟨a.lam, a.first, a.l, a.ordered, a.sorted, a.crossing, a.selberg,
    a.plane, a.regions, a.area, a.pair, a.limits, a.torus, fun h f =>
      (a.place lower h f).normal lower (fun i hi => (a.sorted (show i ≤ 18 by omega)).trans_lt h)⟩

#print axioms PlacementData.normal
end
end Klein.CellComparison
