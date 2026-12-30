import NineteenScalar
import NineteenMoments
import EighteenVariation

/-! # The scalar samples use the central eigenspace -/
namespace Bolza.Deformation
open MeasureTheory Quasi
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000
abbrev allowance := fixedLoss Cub.actual
variable {B : Type} [NormedAddCommGroup B]

structure Partners (B : Type) [NormedAddCommGroup B] where
  A : Type
  G : Type
  [na : NormedAddCommGroup A]
  [ng : NormedAddCommGroup G]
  [sp : NormedSpace ℝ G]
  V : First.Pairing A G 2
  weighted : First.Pairing A G 1
  mass : First.Pairing A B 1
  g : Fin 3 → First.Sample G 2 allowance.f
  h : Fin 2 → First.Sample G 3 allowance.e
  orthogonal : ∀ (b : Bool) (x y : ℝ), ‖x • (h 0).val b + y • (h 1).val b‖^2 =
    x^2 * ‖(h 0).val b‖^2 + y^2 * ‖(h 1).val b‖^2
  plus : Fin 3 → First.Sample A 0.535 allowance.q
  minus : Fin 3 → First.Sample A 0.535 allowance.q
  density : First.Sample A 0.096 allowance.m

attribute [local instance] Partners.na Partners.ng Partners.sp

def Partners.fields (a : Partners B) (f : Fin 3 → First.Sample B 1 allowance.f) :
    First.Fields a.A B a.G Cub.actual allowance :=
  ⟨a.V,a.weighted,a.mass,a.g,f,a.h,a.orthogonal,a.plus,a.minus,a.density⟩

structure Companions (f : Fin 3 → First.Sample B 1 allowance.f) where
  a : Partners B
  moments : (a.fields f).PolynomialMoments
  even : ((a.fields f).component a.plus).Even
  odd : ((a.fields f).component a.minus).Odd

def Companions.samples {f : Fin 3 → First.Sample B 1 allowance.f} (c : Companions f) :
    Samples where
  A := c.a.A
  B := B
  G := c.a.G
  raw := Cub.actual
  loss := allowance
  fields := c.a.fields f
  tiles := (c.a.fields f).tiles_of_moments c.moments
  even := c.even
  odd := c.odd

#print axioms Companions.samples
end
end Bolza.Deformation
