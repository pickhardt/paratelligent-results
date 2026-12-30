import LDual
import LMass
import LRadialIdentity
import LTransport

/-! # Weak point evaluation in a single embedded disk

We work in a fixed frame. A small translation of the averaging
kernel gives a bound throughout a neighborhood of the center, so
there is no need to assume that the center is a Lebesgue point.
-/
namespace Bolza.WeakRank
open MeasureTheory Filter Metric Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3150000
set_option maxRecDepth 21000

def constant : ℝ := 1 / (1.005 * Real.pi)

theorem strict : 4 * Real.pi * constant < 4 := by
  rw [constant,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith [Real.pi_pos]

theorem near_patch {a : ℂ} (h : ‖a‖ < 0.001) : a ∈ patch := by
  rw [in_patch]
  nlinarith [norm_nonneg a]

theorem density_four {z : ℂ} (hz : z ∈ patch) : 4 ≤ density z := by
  have e := in_patch.mp hz
  have p : 0 < 1-‖z‖^2 := by linarith
  rw [density,le_div_iff₀ (by positivity)]
  have b : 1-‖z‖^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  linarith only [pow_le_pow_left₀ p.le b 2]

theorem density_shift {a z : ℂ} (ha : ‖a‖ < 0.001) (hz : z ∈ patch) :
    density z * g (‖z-a‖^2) ≤ 4.04 := by
  have p : 0 < 1-‖z‖^2 := by linarith [in_patch.mp hz]
  rw [density,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [shifted ha (in_patch.mp hz)]

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {p : ℂ → X} {S : Set X}
    {H : ℂ → ℂ} {u : Lp ℂ 2 (vol ν)}

theorem local_estimate (hp : ReadsArea ν p S) (ih : Integrable H)
    (magnitude : ∀ z ∈ patch, ‖H z‖ = density z * ‖u (p z)‖)
    (vanish : ∀ z ∉ patch, H z = 0)
    (weak : ∀ ψ : ℂ → ℂ, (∀ z, ContDiffAt ℝ 2 ψ z) →
      (∀ z, 0.636 < ‖z‖ → ψ z = 0) → (∫ z, D Complex.I ψ z * H z) = 0) :
    ∀ᵐ a : ℂ, ‖a‖ < 0.001 → ‖u (p a)‖^2 ≤ constant * ‖u‖^2 := by
  obtain ⟨ie,le⟩ := estimate hp u
  filter_upwards [ae_identity ih weak] with a ha
  intro small
  have hm := mass_lower
  have mp : 0 ≤ mass := (by positivity : (0:ℝ) ≤ 0.255 * Real.pi).trans hm
  apply dual (weight_integrable a) ie (weighted ih a) (norm_nonneg _) hm (mass_shift a) le
  · rw [ha small,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ ∫ z : ℂ, g (‖z‖^2) from mp),
      magnitude a (near_patch small)]
    rw [mul_comm 4,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (density_four (near_patch small)) (norm_nonneg _)) mp
  · intro z
    by_cases hz : z ∈ patch
    · rw [energy,Set.indicator_of_mem hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pos _),magnitude _ hz]
      exact cost (pos _) (density_pos hz).le (density_shift small hz)
    · rw [energy,Set.indicator_of_not_mem hz,vanish z hz,mul_zero,norm_zero,mul_zero,zero_add]
      exact mul_nonneg (by positivity) (pos _)

#print axioms local_estimate
end
end Bolza.WeakRank
