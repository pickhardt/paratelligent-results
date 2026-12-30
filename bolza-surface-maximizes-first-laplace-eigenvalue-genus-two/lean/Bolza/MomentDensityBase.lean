import MomentData

/-! # The mean of the three squared coefficient norms

The mean is Lipschitz on the product of the three coefficient disks.
This estimate uses the componentwise bounds, independently of the
sharper bound on the mean. -/
namespace Bolza.Moment
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000

def rms (q : Fin 3 → ℂ) : ℝ := (∑ i, ‖q i‖^2)/3

theorem rms_nonneg (q : Fin 3 → ℂ) : 0 ≤ rms q := by
  unfold rms
  positivity

theorem rms_close {q p : Fin 3 → ℂ} {δ : ℝ}
    (h : ∀ i, ‖q i‖ ≤ 0.535 ∧ ‖p i‖ ≤ 0.535 ∧ ‖q i - p i‖ ≤ δ) :
    |rms q - rms p| ≤ 2 * 0.535 * δ := by
  have component (i : Fin 3) : |‖q i‖^2 - ‖p i‖^2| ≤ 2 * 0.535 * δ := by
    obtain ⟨a,b,c⟩ := h i
    rw [sq_sub_sq, abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith only [a,b]) ((abs_norm_sub_norm_le _ _).trans c)
      (abs_nonneg _) (by norm_num)
  rw [rms,rms,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => component i)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact (mul_comm _ _).le

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem bound_sup (f : Lp ℂ ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound h)).trans_eq (ENNReal.toReal_ofReal hC)

theorem sup_bound (f : Lp ℂ ⊤ μ) {C : ℝ} (h : ‖f‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  rw [← eLpNorm_exponent_top,← ofReal_norm_eq_enorm] at hx
  have b := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hx
  rw [ENNReal.toReal_ofReal (norm_nonneg _),← Lp.norm_def] at b
  exact b.trans h

#print axioms rms_close
#print axioms bound_sup
#print axioms sup_bound
end
end Bolza.Moment
