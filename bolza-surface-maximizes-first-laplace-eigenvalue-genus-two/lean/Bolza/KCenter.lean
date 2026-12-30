import KHigh
import IGreenMetric

/-! # The central trial space without a global atlas assumption -/
namespace Bolza.Geo
open Quasi Quasi.Surface Poincare.Center Filter Topology MeasureTheory
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 30500

namespace SharedMetric
variable {D : ChosenDisks} {ρ : Point → ℝ} (a : SharedMetric D ρ)
    (s : CentralSpectral (sharedBase D))

def frames : MonicFrames (sharedBase D).centered (area (sharedBase D).ν) (a.data s).disks :=
  (a.data s).monicFrames (sharedBase D).centered (fun x => Quintic.basePoint (centralId D x))
    (monic_measure (centralId D) (sharedBase D).centered (sharedBase D).charts
      (a.data s).disks (a.cover s)) (a.cover s)

def trials : CenterCharts (sharedBase D) (a.data s).density.product.Q := by
  let q := s.inputs.octagon.layout
  let r := Crossing.TriangleCentral.program
  let w := (a.data s).density.product
  have rank := s.exact_rank (a.frames s) w
  let model := (a.frames s).model w s.meas s.inputs.stokes rank
  have reg := (a.frames s).regular w s.meas s.inputs.stokes rank
  let c := (sharedBase D).centered
  have analytic := (q.adjusted r q.identities s.trace).classical_estimates c
  exact ⟨q.adjusted r q.identities s.trace,q.mirrorGerm,
    q.patches_adjusted r q.identities s.trace s.meas,
    q.quadraticCharts r q.identities s.trace s.meas s.inputs.stokes model reg,
    q.sector_adjusted r q.identities s.trace,q.adjusted_sixDisks r q.identities s.trace,
    Classical.choice analytic.1,analytic.2⟩

private theorem relabel {Y Z : Quintic} (e : Y = Z) {p : Y.Curve → ℂ → Y.Curve}
    (a : Crossing.Forward Y p) :
    Crossing.Forward Z (transported (chosenIdentification e).symm p) := by
  subst Z
  exact a

include a in
theorem base_forward : Crossing.Forward Quintic.base
    (transported (centralId D).symm (sharedBase D).cover) :=
  relabel chosen_base a.forward

#print axioms trials
#print axioms base_forward
end SharedMetric
end
end Bolza.Geo
