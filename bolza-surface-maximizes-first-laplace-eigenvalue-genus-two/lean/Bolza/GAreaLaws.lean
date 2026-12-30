import GAreaTransport
import GGeometry

/-! # Isolating the two curvature identities

For smooth atlas changes the volume identity follows from the disk
area law. It can be omitted from the differential geometric inputs.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option Elab.async false

variable {X : Type} [TopologicalSpace X] {p r : X → ℂ → X}

structure CurvatureLaws (c : Tube.Centered p) (r : X → ℂ → X) where
  K : (X → ℂ) → X → ℝ
  codazzi : ∀ b : X → ℂ, (∀ x, ‖b x‖ < 1) → FrameRegular c b → Codazzi c b →
    ∀ x, K b x * planarDet (fun z => z + b x * star z) = -1
  conformal : ∀ (b : X → ℂ) (u : X → ℝ), (∀ x, ‖b x‖ < 1) → FrameRegular c b → C2 p u →
    Change p r b u → ∀ x, K b x = Real.exp (2*u x) * (-1 - lap r u x)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {ν σ : Measure X}
    {c : Tube.Centered p}

def CurvatureLaws.withArea (k : CurvatureLaws c r) (a : SmoothCharts p r) (d : Tube.Centered r)
    (src : ∀ x, Disk.Chart ν (p x)) (tgt : ∀ x, Disk.Chart σ (r x)) :
    HyperbolicLaws c (area ν) σ r where
  K := k.K
  codazzi := k.codazzi
  conformal := k.conformal
  areaChange _ _ _ _ _ m := a.area_law c d src tgt m

#print axioms CurvatureLaws.withArea
end
end Bolza.Quasi.Surface
