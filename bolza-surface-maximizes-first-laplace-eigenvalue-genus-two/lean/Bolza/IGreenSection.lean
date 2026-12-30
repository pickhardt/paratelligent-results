import IGreenCenter
import HFormLocal

/-! # Local representatives of continuously differentiable one-forms

The coefficient in a centered frame gives a representative in each
disk. The cocycle for the transition derivatives extends its first-order
regularity from each origin to every point of every open disk. Lowering
then gives an ordinary continuous scalar on the surface.
-/
namespace Bolza.Poincare.Center.Disks
open Complex Filter Topology Metric Tube Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)

def Regular (f : X → ℂ) : Prop := ∀ x, ContDiffAt ℝ 1 (diskForm c f x) 0
def scalar (f : X → ℂ) (x : X) : ℝ := (lower (diskForm c f x) 0).re

variable {c} {f g b : X → ℂ}

theorem Regular.all (h : Regular c f) (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ContDiffAt ℝ 1 (diskForm c f x) z := by
  have a : AnalyticAt ℂ (transition c x z) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (shift_denom hz hz))
  have t : ContDiffAt ℝ 1 (transition c x z) z :=
    a.contDiffAt.restrict_scalars ℝ
  have u : ContDiffAt ℝ 1 (deriv (transition c x z)) z :=
    a.deriv.contDiffAt.restrict_scalars ℝ
  have k : ContDiffAt ℝ 1 (diskForm c f (p x z)) (transition c x z z) := by
    rw [transition,shift_zero]
    exact h _
  apply (u.mul (k.comp z t)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact diskForm_change c f x hz hw

theorem Regular.chart (h : Regular c f) (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    scalar c f (p x z) = (lower (diskForm c f x) z).re := by
  have e : diskForm c f x =ᶠ[𝓝 z] fun w => deriv (transition c x z) w *
      diskForm c f (p x z) (transition c x z w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact diskForm_change c f x hz hw
  rw [(one_form_transition hz (unit c x hz) ((h _).differentiableAt le_rfl) e).1]
  rfl

theorem Regular.cont (h : Regular c f) : Continuous (scalar c f) := by
  apply c.continuous_from_center
  intro x
  apply (continuous_re.continuousAt.comp
    (Quasi.Surface.GreenDisk.continuous_lower (h x))).congr
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  exact (h.chart x hz).symm

theorem Regular.mul (h : Regular c f) (m : ∀ x, ContDiffAt ℝ 1 (b ∘ p x) 0) :
    Regular c (b*f) := by
  intro x
  apply ((m x).mul (h x)).congr_of_eventuallyEq
  filter_upwards with z
  simp only [diskForm,Pi.mul_apply,Function.comp_apply]
  ring

private theorem disk_sub (c : Centered p) (f g : X → ℂ) (x : X) :
    diskForm c (f-g) x = fun z => diskForm c f x z - diskForm c g x z := by
  funext z
  simp only [diskForm,Pi.sub_apply,mul_sub]

theorem Regular.sub (h : Regular c f) (k : Regular c g) : Regular c (f-g) := by
  intro x
  rw [disk_sub]
  exact (h x).sub (k x)

theorem scalar_sub (h : Regular c f) (k : Regular c g) :
    scalar c (f-g) = fun x => scalar c f x - scalar c g x := by
  funext x
  simp only [scalar,lower,disk_sub,D_sub I ((h x).differentiableAt le_rfl)
    ((k x).differentiableAt le_rfl),mul_sub,sub_re]

theorem scalar_zero (c : Centered p) {x : X} (z : ∀ᶠ y in 𝓝 x, f y = 0) :
    scalar c f x = 0 := by
  obtain ⟨e,o,k⟩ := c.op x
  have a : ContinuousAt (p x) 0 := k ▸ e.continuousAt o
  have n : ∀ᶠ y in 𝓝 (p x 0), f y = 0 := by rwa [c.center]
  have eq : diskForm c f x =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [a.eventually n] with w hw
    simp only [diskForm,hw,mul_zero]
  simp [scalar,lower,D,eq.fderiv_eq,fderiv_const]

#print axioms Regular.cont
end
end Bolza.Poincare.Center.Disks
