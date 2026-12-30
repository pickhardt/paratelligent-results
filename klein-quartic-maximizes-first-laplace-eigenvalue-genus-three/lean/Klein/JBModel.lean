import JBDisk
import JBMean
import JBEdge

/-! # Construction of the common reference model

The surface, volume and edge norms all use the same finite column
in the Hilbert domain. Its projection, the two traces, the fold
across each edge and both derivative norms are measured with the
same data used by the comparison on a deformed metric. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Tiles
variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : ℝ}

structure ReferenceData (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ) where
  domain : Domain H μ ν
  spectrum : Expansion domain.calculus g
  point : S → KDensity.Point
  f : H
  classAction : Equivariant μ spectrum f (fun x => Tiles.chart (point x))
  boundaries : Edges ν domain.calculus f
  area : μ.real Set.univ = 8 * Real.pi
  lengths : Fin 504 → ℝ
  boundary : ν.real Set.univ = ∑ j, lengths j
  diameter : ∀ j, lengths j ≤ 1
  value : Integrable (fun x => ‖F (diskCoord (point x))‖^2) μ ∧
    ‖domain.u f‖^2 = ∫ x, ‖F (diskCoord (point x))‖^2 ∂μ
  first : Integrable (fun x => gradient (diskCoord (point x))) μ ∧
    ‖domain.d f‖^2 = ∫ x, gradient (diskCoord (point x)) ∂μ
  second : Integrable (fun x => hessian (diskCoord (point x))) μ ∧
    ‖domain.dd f‖^2 = ∫ x, hessian (diskCoord (point x)) ∂μ
  equation : Integrable (fun x => ‖remainder (diskCoord (point x))‖^2) μ ∧
    ‖domain.calculus.shifted f‖^2 = ∫ x, ‖remainder (diskCoord (point x))‖^2 ∂μ

namespace ReferenceData
variable (a : ReferenceData H μ ν g)
abbrev chart (x : S) := Tiles.chart (a.point x)
abbrev calculus : Calculus H := a.domain.calculus
def val (x : S) : Vec := F (a.chart x).z
def dx (x : S) : Vec := Tiles.deriv (a.chart x).z false
def dy (x : S) : Vec := Tiles.deriv (a.chart x).z true

include a in
theorem length : ν.real Set.univ ≤ 504 := by
  rw [a.boundary]
  have h : ∑ j, a.lengths j ≤ ∑ _j : Fin 504, (1:ℝ) := sum_le_sum (fun j _ => a.diameter j)
  exact h.trans (by norm_num)

def surface : SurfaceIntegrals μ ν ‖a.calculus.u a.f‖ ‖a.calculus.shifted a.f‖
    (Edges.J a.calculus a.f) where
  area := a.area
  length := a.length
  coord x := (a.chart x).point
  massInt := a.value.1.congr (Filter.Eventually.of_forall fun x => (a.chart x).mass)
  mass := a.value.2.trans (integral_congr_ae
    (Filter.Eventually.of_forall fun x => (a.chart x).mass))
  residual x := ‖remainder (a.chart x).z‖
  residualInt := a.equation.1
  residualNorm := a.equation.2
  radial := by
    apply Filter.Eventually.of_forall
    intro x
    rw [abs_of_nonneg (norm_nonneg _),← (a.chart x).radius]
    exact Tiles.residual_bound _
  jumpSq := a.boundaries.size (Edges.largest a.calculus a.f)
  jumpInt := a.boundaries.int _
  jumpNorm := a.boundaries.realization _
  trace := Filter.Eventually.of_forall fun x =>
    ⟨_,a.boundaries.y x,a.boundaries.bounds x,a.boundaries.bound _ x⟩

def model : Model μ ν a.calculus g where
  s := a.spectrum.operators
  f := a.f
  mean := a.classAction.zero
  J := Edges.J a.calculus a.f
  surface := a.surface
  jumps := Edges.jumps _ _
  grad := ⟨fun x => gradient (a.chart x).z,a.first.1,a.first.2,
    Filter.Eventually.of_forall fun x => gradient_bound (a.chart x).small⟩
  hess := ⟨fun x => hessian (a.chart x).z,a.second.1,a.second.2,
    Filter.Eventually.of_forall fun x => hessian_bound (a.chart x).small⟩

theorem mass : ∀ᵐ x ∂μ, ‖a.val x‖^2 = KDensity.value (a.model.surface.coord x) :=
  Filter.Eventually.of_forall fun x => (a.chart x).mass

theorem energy : ∀ᵐ x ∂μ, ‖a.dx x‖^2 + ‖a.dy x‖^2 = KDensity.energy (a.model.surface.coord x) :=
  Filter.Eventually.of_forall fun x => (a.chart x).energy

#print axioms model
#print axioms energy
end ReferenceData
end
end Klein.Stability
