import ProjMeas

/-! # Gradients of functions smooth off a null set

Near the interior of a tile the scalar field agrees with a smooth
polynomial in a disk coordinate. Its representative may jump on a
seam. Directional differences recover measurable components of its
gradient almost everywhere, independently of the derivative on the seams.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X} {f : X → ℝ}

theorem chart_grad_ae (hf : Measurable f)
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => p x z)
    (h : ∀ᵐ x ∂μ, DifferentiableAt ℝ (chart p f x) 0) :
    AEStronglyMeasurable (fun x => star (grad p f x)) μ := by
  classical
  have component (v : ℂ) : AEMeasurable (fun x => dir v (chart p f x) 0) μ := by
    let Q (r : ℝ) (x : X) := r • (chart p f x (0 + r⁻¹ • v) - chart p f x 0)
    have hq : ∀ᶠ r in atTop, Measurable (Q r) := by
      have t : Tendsto (fun r : ℝ => (0 + r⁻¹ • v) / 2) atTop (𝓝 (0 : ℂ)) := by
        simpa only [zero_smul, zero_add, zero_div] using
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v).div_const (2 : ℂ)
      filter_upwards [t.eventually hp] with r hr
      have hz : Measurable (fun x => chart p f x 0) := by
        exact hf.comp (show Measurable (fun x => p x (0 / 2)) by
          rw [zero_div]
          exact hp.self_of_nhds)
      exact ((hf.comp hr).sub hz).const_smul r
    let F (r : ℝ) : X → ℝ := if Measurable (Q r) then Q r else fun _ => 0
    have hm (r : ℝ) : AEMeasurable (F r) μ := by
      unfold F
      split
      · exact Measurable.aemeasurable (by assumption)
      · exact measurable_const.aemeasurable
    apply aemeasurable_of_tendsto_metrizable_ae atTop hm
    filter_upwards [h] with x hx
    refine (hx.hasFDerivAt.lim_real v).congr' ?_
    filter_upwards [hq] with r hr
    exact congrFun (show Q r = F r from (if_pos hr).symm) x
  have hg : AEMeasurable (grad p f) μ :=
    aemeasurable_of_re_im (component 1) (component Complex.I)
  exact (Complex.continuous_conj.measurable.comp_aemeasurable hg).aestronglyMeasurable

#print axioms chart_grad_ae
end
end Bolza.Quasi.Surface
