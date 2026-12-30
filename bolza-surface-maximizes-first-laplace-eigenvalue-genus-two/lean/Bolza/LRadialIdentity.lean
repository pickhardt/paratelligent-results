import LPrimitive
import LLebesgue
import LWeight

/-! # A mean value identity for weak solutions

Use the compactly supported test built from two dilates to compare
the fixed radial average with averages on shrinking disks. The
Lebesgue differentiation theorem identifies the limit almost everywhere.
-/
namespace Bolza.WeakRank
open MeasureTheory Poincare Topology Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {H : ℂ → ℂ} (h : Integrable H)

include h

theorem weighted (a : ℂ) : Integrable (fun z : ℂ => (g (‖z-a‖^2) : ℂ) * H z) := by
  have c : Continuous (fun z : ℂ => (g (‖z-a‖^2) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (smooth.continuous.comp ((continuous_id.sub continuous_const).norm.pow 2))
  apply h.bdd_mul c.aestronglyMeasurable
  refine ⟨1,fun z => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos _)]
  exact bound _

private theorem dilated (a : ℂ) {δ : ℝ} (p : 0 < δ) :
    Integrable (fun z : ℂ => ((g (‖z-a‖^2 / δ) / δ : ℝ) : ℂ) * H z) := by
  have c : Continuous (fun z : ℂ => ((g (‖z-a‖^2 / δ) / δ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((smooth.continuous.comp
      (((continuous_id.sub continuous_const).norm.pow 2).div_const δ)).div_const δ)
  apply h.bdd_mul c.aestronglyMeasurable
  refine ⟨1 / δ,fun z => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pos _) p.le)]
  exact div_le_div_of_nonneg_right (bound _) p.le

theorem ae_identity (weak : ∀ ψ : ℂ → ℂ, (∀ z, ContDiffAt ℝ 2 ψ z) →
    (∀ z, 0.636 < ‖z‖ → ψ z = 0) → (∫ z, D Complex.I ψ z * H z) = 0) :
    ∀ᵐ a ∂volume, ‖a‖ < 0.001 → (∫ z : ℂ, (g (‖z-a‖^2) : ℂ) * H z) =
      ((∫ z : ℂ, g (‖z‖^2) : ℝ) : ℂ) * H a := by
  filter_upwards [ae_radial h smooth pos bound cut] with a t
  intro ha
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds t ?_
  filter_upwards [self_mem_nhdsWithin, Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num) |>
    mem_nhdsWithin_of_mem_nhds] with δ hp hd
  change 0 < δ at hp
  change δ < 1 at hd
  obtain ⟨ψ,m,s,d⟩ := primitive smooth hole cut hp hd ha
  have eq := weak ψ m s
  simp only [d,Complex.ofReal_sub,sub_mul] at eq
  exact sub_eq_zero.mp ((integral_sub (weighted h a) (dilated h a hp)).symm.trans eq)

#print axioms ae_identity
end
end Bolza.WeakRank
