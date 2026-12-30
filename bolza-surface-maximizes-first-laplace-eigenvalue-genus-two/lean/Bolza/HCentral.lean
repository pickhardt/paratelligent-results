import HQuadratic
import HMonicModel
import HScalarDiskLaw
import NextApplied
import GAtlas
import MInputs

/-! # Constructing the comparison at the center

The directed side matrices determine the marked orbit, and the shared
cover determines the monic frame. The local weak estimate bounds the real
rank by six. The monic products supply six independent directions. -/
namespace Bolza.Geo
open Quasi Quasi.Surface Poincare.Center Filter Topology MeasureTheory
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 28000

namespace CenterInputs
variable {B : Crossing.Uniformized Quintic.base.moduli} (s : CenterInputs B)

def octagon : Crossing.OctagonCentral B :=
  Crossing.OctagonCentral.fromMatrices s.mark s.sides s.res s.trace

end CenterInputs

namespace UniformAtlases
variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {M : UniformFamily}
    (a : UniformAtlases m M) (s : CenterInputs (M Quintic.base.moduli))

def centerCharts : CenterCharts (M Quintic.base.moduli) m.density.product.Q := by
  let q := s.octagon.layout
  let r := Crossing.TriangleCentral.program
  let w := m.density.product
  have rank := a.frames.weak_rank w s.meas s.stokes s.upper
  let model := a.frames.model w s.meas s.stokes rank
  have reg := a.frames.regular w s.meas s.stokes rank
  let c := (M Quintic.base.moduli).centered
  have analytic := (q.adjusted r q.identities s.trace).classical_estimates c
  exact ⟨q.adjusted r q.identities s.trace,q.mirrorGerm,
    q.patches_adjusted r q.identities s.trace s.meas,
    q.quadraticCharts r q.identities s.trace s.meas s.stokes model reg,
    q.sector_adjusted r q.identities s.trace,q.adjusted_sixDisks r q.identities s.trace,
    Classical.choice analytic.1,analytic.2⟩

#print axioms centerCharts
end UniformAtlases
end
end Bolza.Geo
