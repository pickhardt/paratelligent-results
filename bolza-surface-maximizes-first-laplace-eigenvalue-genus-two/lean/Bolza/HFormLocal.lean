import HOneForm
import HBlendChain

/-! # Holomorphicity in the centered disks

At every interior point the transition to the disk centered there
sends the point to zero. Its derivative supplies the change of
coefficient for a one-form. Holomorphicity at those origins therefore
gives holomorphicity throughout every disk. -/
namespace Bolza.Crossing
open Metric Topology Filter Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)

theorem diskForm_change (f : X → ℂ) (x : X) {z w : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) :
    diskForm c f x w = deriv (transition c x z) w *
      diskForm c f (p x z) (transition c x z w) := by
  rw [diskForm,diskForm,transition_chain c x hz hw,change c x hz hw]
  ring

theorem extend_form (f : X → ℂ) (hol : ∀ x, AnalyticAt ℂ (diskForm c f x) 0) (x : X) :
    AnalyticOnNhd ℂ (diskForm c f x) (ball (0:ℂ) 1) := by
  intro z hz
  have h : AnalyticAt ℂ (transition c x z) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (Tube.shift_denom hz hz))
  have g : AnalyticAt ℂ (diskForm c f (p x z)) (transition c x z z) := by
    rw [transition,Tube.shift_zero]
    exact hol _
  apply (h.deriv.mul (g.comp h)).congr
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (diskForm_change c f x hz hw).symm

#print axioms extend_form
end
end Bolza.Crossing
