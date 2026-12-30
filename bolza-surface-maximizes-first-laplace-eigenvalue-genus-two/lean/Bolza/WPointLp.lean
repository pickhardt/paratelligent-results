import WPointNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Pointwise witnesses for a continuous density of bounded weights -/
namespace Bolza.MassField.PointSample
open MeasureTheory Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private theorem sup_diff (f g : Lp ℂ ⊤ μ) {δ : ℝ} (h : ‖f-g‖ ≤ δ) :
    ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ δ := by
  filter_upwards [enorm_ae_le_eLpNormEssSup (f-g) μ,Lp.coeFn_sub f g] with x hx e
  rw [← eLpNorm_exponent_top,← ofReal_norm_eq_enorm] at hx
  have b := ENNReal.toReal_mono (Lp.eLpNorm_ne_top (f-g)) hx
  rw [ENNReal.toReal_ofReal (norm_nonneg _),← Lp.norm_def,e,Pi.sub_apply] at b
  exact b.trans h

/-- The set of all raw density values is measurable. -/
theorem density_values (n : ℝ) :
    MeasurableSet ((fun z => Radial.density z n) '' {z : ℂ | ‖z‖^2 ≤ 0.17}) := by
  have cl : IsCompact {z : ℂ | ‖z‖^2 ≤ 0.17} := by
    apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_of_sq_le_sq (by linarith only [show ‖z‖^2 ≤ 0.17 from hz]) zero_le_one
  exact (cl.image (density_cont n)).isClosed.measurableSet

theorem raw_measurable (n : ℝ) (p : Fin 3 → Lp ℂ ⊤ μ) :
    NullMeasurableSet {x | ∃ z : ℂ, ‖z‖^2 ≤ 0.17 ∧
      Radial.density z n = (∑ i, ‖p i x‖^2)/3} μ := by
  let G : ℂ × ℂ × ℂ → ℝ := fun z => (‖z.1‖^2 + ‖z.2.1‖^2 + ‖z.2.2‖^2)/3
  have c : Continuous G := by unfold G; fun_prop
  have a (i : Fin 3) := Lp.aestronglyMeasurable (p i)
  have h : AEStronglyMeasurable (fun x => (∑ i, ‖p i x‖^2)/3) μ := by
    simpa only [Fin.sum_univ_three,Function.comp_def,G] using
      c.comp_aestronglyMeasurable ((a 0).prodMk ((a 1).prodMk (a 2)))
  exact h.aemeasurable.nullMeasurableSet_preimage (density_values n)

theorem of_coefficients [TopologicalSpace X] [μ.IsOpenPosMeasure]
    {n δ err : ℝ} (lo : 0.011729 ≤ 3*n^2) (hi : 3*n^2 ≤ 0.011730)
    (small : δ ≤ 0.000001) (budget : 2 * 0.535 * δ ≤ err)
    (p q : Fin 3 → Lp ℂ ⊤ μ) (close : ∀ i, ‖q i - p i‖ ≤ δ)
    (raw : ∀ᵐ x ∂μ, ∃ z : ℂ, ‖z‖^2 ≤ 0.17 ∧
      Radial.density z n = (∑ i, ‖p i x‖^2)/3)
    {F : X → ℝ} (hF : Continuous F)
    (density : ∀ᵐ x ∂μ, F x = (∑ i, ‖q i x‖^2)/3)
    (x : X) : Nonempty (PointSample n err (F x)) := by
  apply everywhere (μ:=μ) hF _ x
  filter_upwards [raw,density,ae_all_iff.mpr (fun i => sup_diff _ _ (close i))] with y h e d
  obtain ⟨z,hz,f⟩ := h
  rw [e]
  exact from_triples lo hi small budget (fun i => p i y) (fun i => q i y) d hz f

#print axioms raw_measurable
#print axioms of_coefficients
end
end Bolza.MassField.PointSample
