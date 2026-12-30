import GChartDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Forward disk germs suffice for the marked atlas

A nondegenerate real derivative provides the inverse germ. Rescaling
both directions by the same factor gives the unit tangent charts.
No regularity of the choice of inverses with respect to the center
is required.
-/
namespace Bolza.Quasi.Surface.Curv
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

variable {X : Type} {p r : X → ℂ → X}

private theorem inverse_disk {F : ℂ → ℂ} (z : F 0 = 0)
    (h : ContDiffAt ℝ 3 F 0) (inj : Function.Injective (fderiv ℝ F 0)) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ ContDiffAt ℝ 3 G 0 ∧
      ∀ᶠ w in 𝓝 (0:ℂ), F (G w) = w := by
  let D := (fderiv ℝ F 0).toLinearMap
  have i : Function.Injective D := inj
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective D ⟨i, LinearMap.surjective_of_injective i⟩).toContinuousLinearEquiv
  have df : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) 0 :=
    (h.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  refine ⟨h.localInverse df hn,?_,?_,?_⟩
  · simpa only [z] using h.localInverse_apply_image df hn
  · simpa only [z] using h.to_localInverse df hn
  · have k := (h.hasStrictFDerivAt' df hn).eventually_right_inverse
    rw [z] at k
    exact k

private def rescale (F : ℂ → ℂ) (z : ℂ) := 2 * F (z/2)

private theorem rescale_smooth {F : ℂ → ℂ} (h : ContDiffAt ℝ 3 F 0) :
    ContDiffAt ℝ 3 (rescale F) 0 := by
  have k : ContDiffAt ℝ 3 F ((0:ℂ)/2) := by simpa using h
  have t : ContDiffAt ℝ 3 (fun z : ℂ => z/2) 0 := contDiffAt_id.div_const _
  exact contDiffAt_const.mul (k.comp 0 t)

private theorem rescale_push {F : ℂ → ℂ} {x : X}
    (h : ∀ᶠ z in 𝓝 (0:ℂ), r x (F z) = p x z) :
    (fun z => Tube.scaled r x (rescale F z)) =ᶠ[𝓝 (0:ℂ)] Tube.scaled p x := by
  have t : Tendsto (fun z : ℂ => z / 2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z / 2) by fun_prop).tendsto 0
  filter_upwards [t.eventually h] with z hz
  rw [Tube.scaled,rescale,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact hz

theorem of_forward
    (h : ∀ x, ∃ F : ℂ → ℂ, F 0 = 0 ∧ ContDiffAt ℝ 3 F 0 ∧
      Function.Injective (fderiv ℝ F 0) ∧ (∀ᶠ z in 𝓝 (0:ℂ), r x (F z) = p x z)) :
    Nonempty (SmoothCharts p r) := by
  choose F origin smooth inj push using h
  choose G center reg inv using fun x => inverse_disk (origin x) (smooth x) (inj x)
  have pull (x : X) : ∀ᶠ w in 𝓝 (0:ℂ), p x (G x w) = r x w := by
    have k : Tendsto (G x) (𝓝 0) (𝓝 0) := by simpa only [center] using (reg x).continuousAt.tendsto
    filter_upwards [k.eventually (push x),inv x] with w e u
    rw [← e,u]
  exact ⟨{
    forward := fun x => rescale (F x)
    backward := fun x => rescale (G x)
    jacobian := fun x => fderiv ℝ (rescale (F x)) 0
    origin := fun x => by simp [rescale,origin]
    derivative := fun x => ((rescale_smooth (smooth x)).differentiableAt (by norm_num)).hasFDerivAt
    push := fun x => rescale_push (push x)
    center := fun x => by simp [rescale,center]
    smooth := fun x => (rescale_smooth (reg x)).of_le (by
      rw [show (3 : WithTop ℕ∞) = 2+1 by norm_num]
      exact le_self_add)
    pull := fun x => rescale_push (pull x)
    forward_smooth := fun x => rescale_smooth (smooth x)
  }⟩

#print axioms of_forward
end
end Bolza.Quasi.Surface.Curv
