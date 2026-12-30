import LBSection
import JSection
import JBResidual
import JMGeometric
import JLocal

/-! # One reference column for the mirror calculation and all deformations

The restriction to the marked collars and the evaluation on area
measure use the same vector in the broken Hilbert domain.  The
local disk frames on the closed tiles are transported to the global
target frame by the unitary used in the mean calculation. The
finite density identities are independent of the deformation. -/
namespace Klein.SpectralSurface
open Stability MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000

variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

structure Base (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  tiling : Tiles.Triangulation H μ ν g
  marked : Marked tiling.sectionData.data.model

attribute [local instance] Base.normed Base.inner

abbrev Base.sectionData (a : Base μ ν g) := a.tiling.sectionData

abbrev Base.data (a : Base μ ν g) := a.sectionData.data

def Base.fields (a : Base μ ν g) : ComplexTest.Fields a.marked.physical where
  e := a.sectionData.eval
  mass := by
    filter_upwards [a.sectionData.value] with x h
    change ‖a.sectionData.eval.val a.sectionData.f x‖^2 =
      KDensity.value (a.sectionData.point x)
    rw [h,LinearIsometryEquiv.norm_map,Tiles.value_eq]
  energy := by
    filter_upwards [a.sectionData.horizontal,a.sectionData.vertical] with x hx hy
    change ‖a.sectionData.eval.dx a.sectionData.f x‖^2 +
      ‖a.sectionData.eval.dy a.sectionData.f x‖^2 = KDensity.energy (a.sectionData.point x)
    rw [hx,hy,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,Tiles.grad_eq,Tiles.energy_eq]

#print axioms Base.fields
end
end Klein.SpectralSurface
