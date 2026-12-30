import TwentyCodeLaw
import TwentyRawMeas
import GaussBound

/-! # Square integrability before gluing

The cubature estimates control the weighted squared norm on the
parameter rectangle, even at its collapsed edge. Pull this estimate
back to the reference triangle. Orthogonality gives the same integral
on every tile, independently of the representatives chosen on seams. -/

namespace Bolza.Triangle
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

private theorem disk_bound {f : ℝ → ℝ → ℝ} (h : Gauss.AnalyticSquare f)
    (z : Plane) (hz : z ∈ rect) : |f z.1 z.2| ≤ 10^24 := by
  obtain ⟨F,_,bound,e⟩ := h.1 z.2 hz.2
  have x : z.1 ∈ Icc (0:ℝ) 1 := ⟨hz.1.1.le,hz.1.2⟩
  rw [← show (F z.1).re = f z.1 z.2 from e z.1 x]
  refine (Complex.abs_re_le_norm _).trans (bound _ ?_)
  rw [Metric.mem_closedBall,dist_eq_norm,
      show (z.1:ℂ) - 1/2 = ((z.1-(1:ℝ)/2:ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [x.1],by linarith [x.2]⟩

private theorem mass_rect {f : ℝ → ℝ → ℝ} (m : Measurable (fun z : Plane => f z.1 z.2)) (an : Gauss.AnalyticSquare (f)) :
    IntegrableOn (fun z : Plane => f z.1 z.2) rect volume := by
  have b : IntegrableOn (fun _ : Plane => (10:ℝ)^24) rect volume := by
    apply IntegrableOn.mono_set (t := square)
    · exact continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · exact fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩
  apply Integrable.mono' b m.aestronglyMeasurable
  have hr : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hr] with z hz
  rw [Real.norm_eq_abs]
  exact disk_bound an z hz

theorem mass_area {f : ℝ → ℝ → ℝ} {d : ℕ} {code : ℝ → ℝ → Fin d → ℝ}
    (mden : Measurable (fun z : Plane => f z.1 z.2))
    (den : ∀ x y, f x y =
      96 * (jac P Q (x,y) * weight (chart P Q (x,y))) * ∑ i, (code x y i)^2)
    (an : Gauss.AnalyticSquare (f)) :
    Integrable (fun z => ∑ i, (code (unparam z).1 (unparam z).2 i)^2) (area P Q) := by
  have fin : ∀ᵐ z ∂volume.restrict (triangle P Q), ENNReal.ofReal (weight z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold area
  rw [integrable_withDensity_iff_integrable_smul' weight_meas fin]
  simp only [ENNReal.toReal_ofReal (weight_nonneg _),smul_eq_mul]
  have m : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Icc
  have der : ∀ x ∈ rect, HasFDerivWithinAt (chart P Q) (fderiv ℝ (chart P Q) x) rect x :=
    fun x _ => (derivative P Q x).1.hasFDerivAt.hasFDerivWithinAt
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [← valid.image]
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m der valid.inj _).mpr
  refine Integrable.congr ((mass_rect mden an).div_const 96) ?_
  filter_upwards [ae_restrict_mem m] with z hz
  rw [(derivative P Q z).2,abs_of_pos (valid.jac_pos hz),smul_eq_mul,unparam_chart hz,
    den z.1 z.2]
  ring

#print axioms mass_area
end
end Bolza.Triangle

namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens Set
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local instance] Model.meas Model.finite

variable {m : Model} {g : TriangleCover m Triangle.P Triangle.Q}
    {d : ℕ} {M : Mat d} {code : ℝ → ℝ → Fin d → ℝ}
    {u : Fin d → m.X → ℝ}

open Triangle in
theorem Painted.square (a : Painted g M code u) (meas : ∀ i, Measurable (u i))
    (orth : Orth M) {f : ℝ → ℝ → ℝ}
    (mden : Measurable (fun z : Plane => f z.1 z.2))
    (den : ∀ x y, f x y =
      96 * (jac P Q (x,y) * weight (chart P Q (x,y))) * ∑ i, (code x y i)^2)
    (an : Gauss.AnalyticSquare (f)) :
    ∀ i, MemLp (u i) 2 m.μ := by
  let F (z : m.X) := ∑ i, u i z ^ 2
  have hm : Measurable F := Finset.measurable_sum _ (fun i _ => (meas i).pow_const 2)
  have hf : IntegrableOn F (⋃ k, g.tile k) m.μ := by
    apply integrableOn_finite_iUnion.mpr
    intro k
    rw [IntegrableOn, ← (g.maps k).map_eq,
      integrable_map_measure hm.aestronglyMeasurable (g.maps k).measurable.aemeasurable]
    refine Integrable.congr (mass_area mden den an) ?_
    filter_upwards [a k] with z hz
    simp only [Function.comp_apply,F,hz,transform_sq orth]
  rw [IntegrableOn,Measure.restrict_congr_set g.cover,Measure.restrict_univ] at hf
  intro i
  apply (memLp_two_iff_integrable_sq (meas i).aestronglyMeasurable).mpr
  apply Integrable.mono' hf ((meas i).pow_const 2).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j z)) (Finset.mem_univ i)

#print axioms Painted.square
end
end Bolza.Quasi.Mirrors
