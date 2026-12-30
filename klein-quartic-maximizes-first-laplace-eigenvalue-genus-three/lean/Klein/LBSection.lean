import LBBanks
import LBMotion
import JSection

/-! # Realization of the broken section over one chamber

Lift a site and a side to the positive and negative face labels.
The geometric hypotheses are the pointwise pullbacks of the section
and its traces and the measure conventions on the two unions. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

open Atlas
structure Triangulation (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ) where
  domain : Domain H μ ν
  spectrum : Expansion domain.calculus g
  chamber : Chamber μ
  f : H
  banks : Banks domain f
  eval : ComplexTest.Evaluation μ domain.calculus
  value : ∀ᵐ x ∂μ, eval.val f x = chamber.UAt x (F (diskCoord (chamber.pointAt x)))
  alongX : ∀ᵐ x ∂μ, eval.dx f x =
    chamber.UAt x (physicalFirst (diskCoord (chamber.pointAt x)) false)
  alongY : ∀ᵐ x ∂μ, eval.dy f x =
    chamber.UAt x (physicalFirst (diskCoord (chamber.pointAt x)) true)
  hess : H →ₗ[ℝ] S → Bool → Bool → Vec
  second : ∀ z, Integrable (fun x => sizeSq (hess z x)) μ ∧
    (∫ x, sizeSq (hess z x) ∂μ) = ‖domain.dd z‖^2
  connection : ∀ᵐ x ∂μ, ∀ i j, hess f x i j =
    chamber.UAt x (physicalSecond (diskCoord (chamber.pointAt x)) i j)
  repr : H →ₗ[ℝ] S → Vec
  isometry : ∀ z, Integrable (fun x => ‖repr z x‖^2) μ ∧
    (∫ x, ‖repr z x‖^2 ∂μ) = ‖z‖^2
  inclusion : ∀ z, ∀ᵐ x ∂μ, repr (domain.u z) x = eval.val z x
  laplace : ∀ z, ∀ᵐ x ∂μ, repr (domain.lap z) x = -hess z x false false - hess z x true true
  constants : Constants μ spectrum repr

namespace Triangulation
variable (a : Triangulation H μ ν g)

def sectionData : SectionData H μ ν g where
  domain := a.domain
  spectrum := a.spectrum
  point := a.chamber.pointAt
  f := a.f
  classAction := a.chamber.equivariance a.spectrum a.f a.repr a.constants (by
    filter_upwards [a.inclusion a.f,a.value] with x hx h
    exact hx.trans h)
  boundaries := a.banks.sections
  area := a.chamber.area_total
  lengths j := Atlas.length (Atlas.number j).1
  boundary := a.banks.edges.total
  diameter j := short (Atlas.number j).1
  eval := a.eval
  value := a.value
  alongX := a.alongX
  alongY := a.alongY
  hess := a.hess
  second := a.second
  connection := a.connection
  repr := a.repr
  isometry := a.isometry
  inclusion := a.inclusion
  laplace := a.laplace

#print axioms sectionData
end Triangulation
end
end Klein.Stability.Tiles

