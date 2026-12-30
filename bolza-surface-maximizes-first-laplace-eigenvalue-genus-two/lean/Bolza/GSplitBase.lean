import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic.Ring

/-! # The odd part of a squared Beltrami norm

The reflected direction changes the sign of one of the two real
components. Polarization gives the odd part, so one needs the uniform
norm of just one component and the integral norm of the other. -/
namespace Bolza.Green
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem reflect_cancel (r z : ℂ) (hr : ‖r‖ = 1) :
    r^2 * star ((-r)^2 * star z) = z := by
  rw [neg_sq,star_mul',star_star,star_pow,← mul_assoc,← mul_pow,mul_comm r]
  simp [Complex.star_def,Complex.conj_mul',hr]

theorem reflect_norm (r z : ℂ) (hr : ‖r‖ = 1) : ‖r^2 * star z‖ = ‖z‖ := by
  rw [norm_mul,norm_pow,hr,one_pow,one_mul,norm_star]

theorem odd_polarization (a d : ℂ) :
    ‖(‖a+d‖^2 - ‖a-d‖^2)/2‖ ≤ 2*‖a‖*‖d‖ := by
  rw [norm_add_sq_real,norm_sub_sq_real,
    show (‖a‖^2 + 2*⟪a,d⟫_ℝ + ‖d‖^2 - (‖a‖^2 - 2*⟪a,d⟫_ℝ + ‖d‖^2))/2 =
      2*⟪a,d⟫_ℝ by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem norm_squared_bound (f : C(X,ℝ)) {u : X → ℂ} (v : Lp ℂ 2 μ)
    (he : ∀ x, f x = ‖u x‖^2) (hv : (v : X → ℂ) =ᵐ[μ] u)
    {B : ℝ} (cap : ∀ x, ‖u x‖ ≤ B) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ B * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f,hv] with x h g
  rw [h,g,he,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (cap x) (norm_nonneg _)

theorem odd_squared_bound (f : C(X,ℝ)) {u w : X → ℂ} (v : Lp ℂ 2 μ)
    (he : ∀ x, f x = (‖u x + w x‖^2 - ‖u x - w x‖^2)/2)
    (hv : (v : X → ℂ) =ᵐ[μ] w) {B : ℝ} (cap : ∀ x, ‖u x‖ ≤ B) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ 2 * B * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f,hv] with x h g
  rw [h,g,he]
  exact (odd_polarization _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cap x) (by norm_num)) (norm_nonneg _))

#print axioms reflect_cancel
#print axioms odd_polarization
#print axioms norm_squared_bound
#print axioms odd_squared_bound
end
end Bolza.Green
