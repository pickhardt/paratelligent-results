import EighteenBranchChain
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Uniform Cauchy estimates and measurable dependence for disk jets. -/
namespace Bolza.Crossing
open Filter Topology Metric MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
def repeated (F : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => F
  | r+1 => deriv (repeated F r)

theorem repeated_analytic {F : ℂ → ℂ} {z : ℂ} (a : AnalyticAt ℂ F z) (r : ℕ) :
    AnalyticAt ℂ (repeated F r) z := by
  induction r with
  | zero => exact a
  | succ _ h => exact h.deriv

variable {X : Type} (F : X → ℂ → ℂ)
    (h : ∀ x, AnalyticOnNhd ℂ (F x) (ball (0:ℂ) 1))
include h

theorem cauchy_uniform
    (bound : ∀ R : ℝ, 0 < R → R < 1 → ∃ C : ℝ, ∀ x, ∀ z ∈ ball (0:ℂ) R, ‖F x z‖ ≤ C)
    (r : ℕ) (R : ℝ) (hr : 0 < R) (hr' : R < 1) :
    ∃ C : ℝ, ∀ x, ∀ z ∈ ball (0:ℂ) R, ‖repeated (F x) r z‖ ≤ C := by
  induction r generalizing R with
  | zero => exact bound R hr hr'
  | succ r ih =>
    let d := (1-R)/2
    have hd : 0 < d := by unfold d; linarith
    have hd' : R+d < 1 := by unfold d; linarith
    obtain ⟨C,k⟩ := ih (R+d) (by linarith) hd'
    refine ⟨C/d,fun x z hz => ?_⟩
    have sub : closedBall z d ⊆ ball (0:ℂ) (R+d) := by
      intro w hw
      rw [mem_ball,dist_comm]
      rw [mem_ball,dist_comm] at hz
      rw [mem_closedBall,dist_comm] at hw
      exact (dist_triangle _ z _).trans_lt (add_lt_add_of_lt_of_le hz hw)
    have hol : DifferentiableOn ℂ (repeated (F x) r) (closedBall z d) := by
      intro w hw
      exact (repeated_analytic (h x w (ball_subset_ball hd'.le (sub hw))) r).differentiableAt.differentiableWithinAt
    rw [repeated]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    · exact (hol.mono closure_ball_subset_closedBall).diffContOnCl
    · intro w hw
      exact k x w (sub (sphere_subset_closedBall hw))

theorem repeated_measurable [MeasurableSpace X]
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => F x z)) (r : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => repeated (F x) r z) := by
  classical
  induction r with
  | zero => exact m
  | succ r ih =>
    filter_upwards [ih.eventually_nhds,ball_mem_nhds (0:ℂ) zero_lt_one] with z hz b
    let R := fun w x => slope (repeated (F x) r) z w
    have mr : ∀ᶠ w in 𝓝[≠] z, Measurable (R w) := by
      filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with w hw
      simp only [R,slope_def_field]
      exact (hw.sub hz.self_of_nhds).div_const _
    let S := fun w => if Measurable (R w) then R w else fun _ => (0:ℂ)
    have ms (w : ℂ) : Measurable (S w) := by
      unfold S
      split
      · assumption
      · exact measurable_const
    apply measurable_of_tendsto_metrizable' (𝓝[≠] z) ms
    refine Tendsto.congr' (f₁ := R) ?_ ?_
    · filter_upwards [mr] with w hw
      exact (if_pos hw).symm
    rw [tendsto_pi_nhds]
    intro x
    exact hasDerivAt_iff_tendsto_slope.mp
      (repeated_analytic (h x z b) r).differentiableAt.hasDerivAt

end
end Bolza.Crossing
