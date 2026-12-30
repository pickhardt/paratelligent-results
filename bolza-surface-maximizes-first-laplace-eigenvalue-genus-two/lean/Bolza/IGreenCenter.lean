import IGreenScale
import WStokesShift
import WPointGerm

/-! # The lowered flux is a continuous scalar

The coefficients in the frame at each point need not be continuous.
The holomorphic transition law makes the lowered scalar in the frame at
a moving point agree with its expression in a fixed open disk.
-/
namespace Bolza.Quasi.Surface.GreenDisk
open Poincare Poincare.Center Complex Filter Topology Metric Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    (c : Centered p) {u f : X → ℝ}

def field (p : X → ℂ → X) (u f : X → ℝ) (x : X) := flux (u ∘ p x) (f ∘ p x)
def divergence (p : X → ℂ → X) (u f : X → ℝ) (x : X) :=
  4 * (lower (field p u f x) 0).re

omit [TopologicalSpace X] in
theorem field_smooth (hu : ∀ x, ContDiffAt ℝ 1 (u ∘ p x) 0)
    (hf : ∀ x, ContDiffAt ℝ 2 (f ∘ p x) 0) (x : X) :
    ContDiffAt ℝ 1 (field p u f x) 0 :=
  smooth (hu x) (hf x)

include c in
theorem field_germ (u : X → ℝ) (hf : ∀ x, ContDiffAt ℝ 2 (f ∘ p x) 0)
    (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    field p u f x =ᶠ[𝓝 z]
      fun w => deriv (transition c x z) w * field p u f (p x z) (transition c x z w) := by
  let Z := transition c x z
  have z0 : Z z = 0 := shift_zero _ _
  have d : DifferentiableAt ℂ Z z := shift_diff hz _
  have g : ∀ᶠ a in 𝓝 (Z z), ContDiffAt ℝ 2 (f ∘ p (p x z)) a := by
    rw [z0]
    exact (hf _).eventually (by norm_num)
  filter_upwards [isOpen_ball.mem_nhds hz,d.continuousAt.eventually g] with w hw i
  have t : DifferentiableAt ℂ Z w :=
    ((((hasDerivAt_id' w).sub_const z).div
      (((hasDerivAt_id' w).const_mul (star z)).const_sub 1)
      (shift_denom hz hw)).const_mul _).differentiableAt
  apply flux_change t (i.differentiableAt (by norm_num))
  · exact congrArg u (change c x hz hw).symm
  · filter_upwards [isOpen_ball.mem_nhds hw] with a ha
    exact congrArg f (change c x hz ha).symm

include c in
theorem field_tensor (u : X → ℝ) (hf : ∀ x, ContDiffAt ℝ 2 (f ∘ p x) 0)
    (x : X) : ∀ᶠ z in 𝓝 (0:ℂ),
      field p u f x z = deriv (transition c x z) z * field p u f (p x z) 0 := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  have e := (field_germ c u hf x hz).self_of_nhds
  dsimp only at e
  rwa [show transition c x z z = 0 from shift_zero _ _] at e

theorem continuous_lower {ω : ℂ → ℂ} (h : ContDiffAt ℝ 1 ω 0) :
    ContinuousAt (lower ω) 0 := by
  have g : ContDiffAt ℝ 0 gap 0 :=
    contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)
  have k : ContDiffAt ℝ 0 metricInv 0 := (g.mul g).mul contDiffAt_const
  have d := h.fderiv_right (m:=0) (by norm_num)
  have a : ContDiffAt ℝ 0 (D I ω) 0 :=
    ((d.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (d.clm_apply contDiffAt_const))).mul contDiffAt_const
  exact (k.mul a).continuousAt

include c in
theorem continuous_divergence (hu : ∀ x, ContDiffAt ℝ 1 (u ∘ p x) 0)
    (hf : ∀ x, ContDiffAt ℝ 2 (f ∘ p x) 0) : Continuous (divergence p u f) := by
  apply c.continuous_from_center
  intro x
  have a : ContinuousAt (fun z => 4 * (lower (field p u f x) z).re) 0 :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (continuous_lower (field_smooth hu hf x)))
  apply a.congr
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  have e := (one_form_transition hz (unit c x hz)
    ((field_smooth hu hf (p x z)).differentiableAt le_rfl)
    (field_germ c u hf x hz)).1
  rw [e]
  rfl

#print axioms continuous_divergence
end
end Bolza.Quasi.Surface.GreenDisk
