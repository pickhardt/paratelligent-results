import HInverse
import WStokesShift
import GeoDiskRadius

/-! The derivative comparison only uses local injectivity of the target
chart. This applies up to the radius at which the cutoff vanishes. -/
namespace Bolza.Quasi.QCenter.Active
open Metric Filter Topology Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
  (c : Centered p) (sys : PeriodDisk.BolzaSystole p)
include c sys

theorem compare (y : X) {Z : ℂ → ℂ} {z : ℂ} {r : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) (hw : Z z ∈ ball (0:ℂ) 1)
    (dif : DifferentiableAt ℂ Z z)
    (same : ∀ᶠ w in 𝓝 z, p (p y z) (shift (Z z) r (Z w)) = p y w) :
    deriv (transition c y z) z = r / gap (Z z) * deriv Z z := by
  have l := (shift_diff hw r).hasDerivAt.comp z dif.hasDerivAt
  have d := (shift_diff hz (Poincare.Center.phase c y z)).hasDerivAt
  have eq : transition c y z =ᶠ[𝓝 z] shift (Z z) r ∘ Z := by
    have patch : PeriodDisk.patch ∈ 𝓝 (0:ℂ) :=
      closedBall_mem_nhds _ PeriodDisk.radius_pos
    have left : ∀ᶠ w in 𝓝 z, shift (Z z) r (Z w) ∈ PeriodDisk.patch :=
      l.continuousAt.preimage_mem_nhds (by rw [Function.comp_apply,shift_zero]; exact patch)
    have right : ∀ᶠ w in 𝓝 z, transition c y z w ∈ PeriodDisk.patch :=
      d.continuousAt.preimage_mem_nhds (by rw [shift_zero]; exact patch)
    filter_upwards [same,left,right,isOpen_ball.mem_nhds hz] with w e a b m
    apply sys.embedded (p y z) b a
    exact (Poincare.Center.change c y hz m).trans e.symm
  rw [← deriv_shift (r:=r) hw]
  exact (l.congr_of_eventuallyEq eq).deriv

theorem at_zero (y : X) : deriv (transition c y 0) 0 = 1 := by
  have h : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have e := compare c sys y (Z:=id) (r:=1) h h (differentiableAt_id)
    (Eventually.of_forall fun w => by simp [shift,c.center])
  simpa [gap] using e

end
end Bolza.Quasi.QCenter.Active
