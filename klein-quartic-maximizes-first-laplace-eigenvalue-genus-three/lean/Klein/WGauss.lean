import WGreen
import WCoreSmooth

/-! The classical divergence theorem on a triangle in the disk.
The vector components refer to the orthonormal frame in the two chart
directions, and both outward fluxes occur with positive signs. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

abbrev VF := Face → Bool → ℂ → ℝ

def divAt (F : Bool → ℂ → ℝ) (z : ℂ) :=
  rgradient (F false) z false + rgradient (F true) z true + z.re * F false z + z.im * F true z

def normalAt (F : Bool → ℂ → ℝ) (s : Wall) (y : ℝ) :=
  F false (pt s y) * (Radial.outward s y).re + F true (pt s y) * (Radial.outward s y).im

def flow (F : VF) (p : Sides) (b : Bool) :=
  normalAt (F (bankFace p b)) (segments.wall p) (segments.y p)

def Gauss : Prop := ∀ F : VF,
  (∀ i j z, ‖z‖ < 1 → ContDiffAt ℝ 1 (F i j) z) →
  (∫ x : Faces, divAt (F x.1) x.2.val ∂μ) = ∫ p, flow F p false + flow F p true ∂ν

def greenField (f u : ℂ → ℝ) (j : Bool) (z : ℂ) := u z * rgradient f z j
def radialField (u : ℂ → ℝ) (j : Bool) (z : ℂ) := Radial.field j z * u z
def vSq (f : ℂ → ℝ) (z : ℂ) := rgradient f z false ^ 2 + rgradient f z true ^ 2

#print axioms Gauss
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
