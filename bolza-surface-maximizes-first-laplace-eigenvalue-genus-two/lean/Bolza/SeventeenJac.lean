import SixteenTransfer
import SeventeenDet
import Mathlib.MeasureTheory.Function.Jacobian

/-! # From a metric transition to Fermi area

In a disk chart, the absolute determinant of the transition cancels
the square of the conformal factor in the probability area measure.
The injectivity needed for the change of variables follows from
injectivity of the original projection on the chosen set. -/
namespace Bolza.Tube
open MeasureTheory Set Metric Real
noncomputable section
set_option maxHeartbeats 2000000

theorem local_area
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X} {p q : ℂ → X}
    {ℓ : ℝ} (hl : 0 < ℓ) (chart : Bolza.Disk.Chart ν p) {U : Set ℂ}
    (hu : MeasurableSet U) (hi : InjOn q U) (D : ℂ → ℂ)
    (hc : ∀ u ∈ U, DifferentiableAt ℝ D u)
    (he : ∀ u ∈ U, D u ∈ ball (0:ℂ) 1 ∧ p (D u) = q u)
    (hm : ∀ u ∈ U, ∀ v : ℂ, 4 * ‖fderiv ℝ D u v‖^2 =
      (1-‖D u‖^2)^2 * ((ℓ * weight u.im)^2*v.re^2 + R^2*v.im^2)) :
    ν (q '' U) = ∫⁻ z in U, ENNReal.ofReal (ℓ * R / (4*π) * weight z.im) := by
  have hd : ∀ z ∈ U, HasFDerivWithinAt D (fderiv ℝ D z) U z :=
    fun z hz => (hc z hz).hasFDerivAt.hasFDerivWithinAt
  have inj : InjOn D U := by
    intro x hx y hy eq
    apply hi hx hy
    rw [← (he x hx).2, ← (he y hy).2, eq]
  have hp : InjOn p (D '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [(he x hx).2, (he y hy).2] at eq
    exact congrArg D (hi hx hy eq)
  have hs : D '' U ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨u,hu',rfl⟩
    exact (he u hu').1
  have eq : p '' (D '' U) = q '' U := by
    rw [image_image]
    exact Set.image_congr fun u hu' => (he u hu').2
  rw [← eq, chart.area _ (measurable_image_of_fderivWithin hu hd inj) hs hp,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hu hd inj]
  refine setLIntegral_congr_fun hu (Filter.Eventually.of_forall ?_)
  intro z hz
  have hD := (he z hz).1
  rw [mem_ball,dist_zero_right] at hD
  have hn : 1 - ‖D z‖^2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hD (by decide : (2:ℕ) ≠ 0))).ne'
  rw [← ENNReal.ofReal_mul (abs_nonneg _),
    metric_det (mul_pos hl (weight_pos z.im)) (hm z hz), Disk.den]
  congr 1
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

#print axioms local_area
end
end Bolza.Tube
