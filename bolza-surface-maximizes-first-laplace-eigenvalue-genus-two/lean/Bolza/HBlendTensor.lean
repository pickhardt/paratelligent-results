import HBlend
import HBlendChain

namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Weight Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (d : DiskColumn p q.center q.mirrors)

theorem blendChart_zero (x : X) :
    q.blendChart d x 0 = 4 * star (q.blendCoeff d x) := by
  rw [blendChart,transition_at_origin,one_pow,one_mul,centered.center]

theorem blendChart_tensor : Tensor centered 2 (q.blendChart d) :=
  moving_tensor centered (fun y => 4 * star (q.blendCoeff d y)) 2

theorem blendChart_form (s : Stokes centered (area ν))
    (h : ∀ x, ContDiffAt ℝ 1 (q.blendChart d x) 0) :
    (atlas centered s).Form 2 (q.blendChart d) :=
  section_form centered s (q.blendChart_tensor d) h

#print axioms blendChart_zero
#print axioms blendChart_tensor
#print axioms blendChart_form
end
end Bolza.Quasi.Surface.Layout
