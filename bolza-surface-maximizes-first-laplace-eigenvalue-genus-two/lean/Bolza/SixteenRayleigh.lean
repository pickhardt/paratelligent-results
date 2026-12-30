import SixteenNumerics

/-! # The half-cylinder spectral test

NeumannGap is the usual Poincaré inequality for the rescaled
one-dimensional problem. In particular, the trial function itself
is not required to have vanishing normal derivative at the endpoints.
-/
namespace Bolza.Tube
open Set Real
noncomputable section
set_option maxHeartbeats 1600000

def variance (u : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, u x^2 * weight x) -
    (∫ x in (0:ℝ)..1, u x * weight x)^2 / (∫ x in (0:ℝ)..1, weight x)

def NeumannGap (ξ : ℝ) : Prop :=
  ∀ u v : ℝ → ℝ, Continuous u → Continuous v → (∀ x, HasDerivAt u (v x) x) →
    ξ * R^2 * variance u ≤ ∫ x in (0:ℝ)..1, v x^2 * weight x

theorem trial_denominator : 0.0206226393237 < variance poly := by
  have m : 1.46168870059319 ≤ ∫ x in (0:ℝ)..1, weight x := by
    have k := m0.1
    simp only [moment, pow_zero, one_mul] at k
    linarith only [k]
  have p := pow_le_pow_left₀ (by linarith only [mean_box.1]) mean_box.2 2
  have u : (∫ x in (0:ℝ)..1, poly x * weight x)^2 /
      (∫ x in (0:ℝ)..1, weight x) < 0.06635816289785 := by
    rw [div_lt_iff₀ (by linarith only [m] : 0 < ∫ x in (0:ℝ)..1, weight x)]
    linarith only [m,p]
  unfold variance
  linarith only [u,mass_box.1]

theorem trial_quotient :
    (∫ x in (0:ℝ)..1, slope x^2 * weight x) / (R^2 * variance poly) < 3.838878 := by
  have h := trial_denominator
  rw [div_lt_iff₀ (mul_pos (by norm_num [R]) (by linarith only [h]))]
  unfold R
  linarith only [energy_box.2,h]

theorem NeumannGap.lt {ξ : ℝ} (e : NeumannGap ξ) : ξ < 3.838878 := by
  apply lt_of_le_of_lt _ trial_quotient
  rw [le_div_iff₀ (mul_pos (by norm_num [R]) (by linarith only [trial_denominator])), ← mul_assoc]
  exact e poly slope poly_cont slope_cont trial_deriv

theorem numerical_systole {ℓ : ℝ} (hl : 0 < ℓ) (h : 2*π ≤ ℓ*sinh R) :
    2.745426 < ℓ := by
  linarith only [Real.pi_gt_d20, h, mul_le_mul_of_nonneg_left hyperbolic.2.1 hl.le]

#print axioms trial_quotient
#print axioms NeumannGap.lt
#print axioms numerical_systole
end
end Bolza.Tube
