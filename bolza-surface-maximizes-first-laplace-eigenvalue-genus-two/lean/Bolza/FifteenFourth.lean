import FifteenParseval
import FifteenConvolution

/-! # Normalized second and fourth moments

Apply the diagonal norm identity first to a form and then to its square.
The coefficient contraction bounds the latter integral before the common
normalization is applied.
-/
namespace Bolza.Crossing
open MeasureTheory
set_option maxHeartbeats 1400000

theorem Orthogonal.normalized {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ρ : Ω → ℝ} {u v : Ω → ℂ} (s : Orthogonal ν ρ u v) (D : ℕ) (c : ℕ → ℂ)
    {R : ℝ} (hb : bomb D c = R^2) (hr : R ≠ 0) :
    let p := fun x => ((D:ℝ)+1) / R^2 * ‖form D c (u x) (v x)‖^2
    Integrable (fun x => ρ x * p x) ν ∧ (∫ x, ρ x * p x ∂ν) = 1 ∧
      Integrable (fun x => ρ x * p x ^ 2) ν ∧
      (∫ x, ρ x * p x ^ 2 ∂ν) ≤ ((D:ℝ)+1)^2 / (2*D+1:ℝ) := by
  let a := ((D:ℝ)+1) / R^2
  obtain ⟨i₁, e₁⟩ := s.norm D c
  obtain ⟨i₂, e₂⟩ := s.norm (2*D) (conv D c)
  have h₂ := bomb_conv D c
  rw [hb] at e₁ h₂
  simp only [form_conv, norm_pow, Nat.cast_mul, Nat.cast_ofNat] at i₂ e₂
  have hd : (D:ℝ)+1 ≠ 0 := by positivity
  intro p
  have eq₁ (x : Ω) : ρ x * p x = a * (ρ x * ‖form D c (u x) (v x)‖^2) :=
    mul_left_comm _ _ _
  have eq₂ (x : Ω) : ρ x * p x ^ 2 = a^2 * (ρ x * (‖form D c (u x) (v x)‖^2)^2) := by
    unfold p
    rw [mul_pow, mul_left_comm]
  simp_rw [eq₁, eq₂]
  refine ⟨i₁.const_mul _, ?_, i₂.const_mul _, ?_⟩
  · rw [integral_const_mul, e₁]
    unfold a
    field_simp
  · rw [integral_const_mul, e₂]
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      h₂ (by positivity : 0 ≤ (2*D+1:ℝ))) (sq_nonneg a)) ?_
    unfold a
    rw [div_pow, div_mul_div_comm, mul_comm (((D:ℝ)+1)^2), mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hr))]

#print axioms Orthogonal.normalized
end Bolza.Crossing
