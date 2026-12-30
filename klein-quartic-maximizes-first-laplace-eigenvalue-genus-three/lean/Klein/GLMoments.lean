import GLRay
/-! # Weighted mass and gradient from the unweighted projection error

Young's inequality with parameters 1/1000 and 1000 absorbs the
projection error directly under the integral. The argument works in
every normed fiber, in particular for real values and complex gradients. -/
namespace Klein.Stability
open Finset MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000
variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] {μ : Measure S}

def density (f : ℕ → S → E) (x : S) := ∑ i ∈ range 8, ‖f i x‖^2

structure Weight (μ : Measure S) (m : S → ℂ) (t : ℝ) : Prop where
  bounded : ∀ᵐ x ∂μ, ‖m x‖ ≤ 0.51*t
  integrable : Integrable (fun x => ‖m x‖^2) μ
  size : (∫ x, ‖m x‖^2 ∂μ) = t^2

theorem weighted_sum {m : S → ℂ} {t B L : ℝ} (w : Weight μ m t)
    (F Y : ℕ → S → E) (rows : ∀ i ∈ range 8, Integrable (fun x => ‖m x‖^2 * ‖Y i x‖^2) μ)
    (point : ∀ᵐ x ∂μ, density F x ≤ B)
    (hi : Integrable (density (F - Y)) μ)
    (err : (∫ x, density (F - Y) x ∂μ) ≤ (1/10^15:ℝ)^2)
    (budget : 1.001*B + 1001*0.51^2*(1/10^15:ℝ)^2 ≤ L) :
    (∑ i ∈ range 8, moment μ m (Y i)) ≤ L*t^2 := by
  let r := fun i x => ‖m x‖^2 * ‖Y i x‖^2
  have i₁ := w.integrable.const_mul (1.001*B)
  have i₂ := hi.const_mul (1001*(0.51*t)^2)
  have key := integral_mono_ae (integrable_finset_sum (range 8) (f:=r) rows) (i₁.add'' i₂) (by
    filter_upwards [w.bounded,point] with x bound h
    have y := sum_le_sum (s:=range 8) (fun i _ => young (F i x) (Y i x))
    rw [sum_add_distrib,← mul_sum,← mul_sum] at y
    have d : 0 ≤ density (F-Y) x := sum_nonneg (fun _ _ => sq_nonneg _)
    have j : density Y x ≤ 1.001*B + 1001*density (F-Y) x :=
      y.trans (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)
    have e := mul_le_mul_of_nonneg_left j (sq_nonneg ‖m x‖)
    have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bound 2) d
    change (∑ i ∈ range 8, ‖m x‖^2 * ‖Y i x‖^2) ≤ _
    rw [← mul_sum]
    change ‖m x‖^2 * density Y x ≤ _
    linarith only [e,z])
  rw [integral_finset_sum _ (f:=r) rows,integral_add i₁ i₂,
    integral_const_mul,integral_const_mul,w.size] at key
  refine key.trans ?_
  linarith only [mul_le_mul_of_nonneg_left err (sq_nonneg (0.51*t)),
    mul_le_mul_of_nonneg_right budget (sq_nonneg t)]

#print axioms weighted_sum
end
end Klein.Stability
