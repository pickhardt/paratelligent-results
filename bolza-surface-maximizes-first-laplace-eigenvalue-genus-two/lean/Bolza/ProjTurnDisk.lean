import ProjGauge
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Reorientation preserves the covering geometry

The oriented disk may be rotated independently at each center without
changing the chart area formula or the change-of-center property. This
allows one choice of angular coordinates to serve both spectral and
measure-theoretic purposes.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {a : X → ℂ} (ha : ∀ x, ‖a x‖ = 1)

private theorem rotated_ball (A : ℂ ≃ₗᵢ[ℝ] ℂ) {z : ℂ} (hz : z ∈ Tube.unitDisk) :
    A z ∈ Tube.unitDisk := by
  simpa only [Tube.unitDisk,mem_ball,dist_zero_right,A.norm_map] using hz

private theorem unit_product {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hu,one_pow,
    Complex.ofReal_one]

include ha in
theorem center_turn (c : Tube.Centered p) : Tube.Centered (turnCharts p a) where
  op x := by
    obtain ⟨e,h₀,eq⟩ := c.op x
    let A := rotateTangent (a x) (ha x)
    refine ⟨A.toHomeomorph.transPartialHomeomorph e,?_,?_⟩
    · change A 0 ∈ e.source
      rwa [map_zero]
    · funext z
      exact congrFun eq (A z)
  center x := by simp [turnCharts,c.center]
  move x z hz := by
    obtain ⟨r,hr,h⟩ := c.move x _ (rotated_ball (rotateTangent (a x) (ha x)) hz)
    let y := p x (a x * z)
    refine ⟨(a y)⁻¹ * (r * a x),by rw [norm_mul,norm_inv,norm_mul,ha,hr,ha,inv_one,one_mul,one_mul],
      fun w hw => ?_⟩
    have aw := h _ (rotated_ball (rotateTangent (a x) (ha x)) hw)
    change p y (r * ((a x*w - a x*z)/(1-star (a x*z)*(a x*w)))) = p x (a x*w) at aw
    have e : star (a x*z)*(a x*w) = star z * w := by
      rw [star_mul,mul_assoc,← mul_assoc (star (a x)),unit_product (ha x),one_mul]
    rw [e,← mul_sub,mul_div_assoc,← mul_assoc r] at aw
    change p y (a y * ((a y)⁻¹ * (r * a x) * _)) = p x (a x * w)
    rw [mul_assoc (a y)⁻¹,mul_inv_cancel_left₀ (norm_ne_zero_iff.mp ((ha y).trans_ne one_ne_zero))]
    exact aw
  onto := by
    obtain ⟨o,ho⟩ := c.onto
    let A := rotateTangent (a o) (ha o)
    refine ⟨o,fun x => ?_⟩
    obtain ⟨z,hz,eq⟩ := ho x
    refine ⟨A.symm z,rotated_ball A.symm hz,?_⟩
    change p o (A (A.symm z)) = x
    rwa [A.apply_symm_apply]

variable [MeasurableSpace X] {ν μ : Measure X}

include ha in
theorem chart_turn (charts : ∀ x, Disk.Chart ν (p x)) (x : X) :
    Disk.Chart ν (turnCharts p a x) := by
  let A := rotateTangent (a x) (ha x)
  change Disk.Chart ν (p x ∘ A)
  refine ⟨(charts x).cont.comp A.continuous.continuousOn (fun _ hz => rotated_ball A hz),
    (charts x).meas.comp A.continuous.measurable,?_⟩
  intro s hs sub inj
  have emb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have u : A '' s ⊆ Tube.unitDisk := by
    rintro _ ⟨z,hz,rfl⟩
    exact rotated_ball A (sub hz)
  have v : InjOn (p x) (A '' s) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ e
    exact congrArg A (inj hz hw e)
  rw [Set.image_comp,(charts x).area _ (emb.measurableSet_image' hs) u v,
    ← A.measurePreserving.setLIntegral_comp_emb emb (fun z => ENNReal.ofReal (Disk.den z)) s]
  simp only [Disk.den,A.norm_map]

variable [BorelSpace X] [CompactSpace X]

theorem Resolution.recentered (r : Resolution μ p) (c : Tube.Centered p)
    (charts : ∀ x, Disk.Chart ν (p x)) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => turnCharts p a x z) ∧
      Tube.Centered (turnCharts p a) ∧ (∀ x, Disk.Chart ν (turnCharts p a x)) ∧
      ∃ s : Resolution μ (turnCharts p a), s.b = r.b ∧ s.lam = r.lam ∧ s.φ = r.φ := by
  obtain ⟨b,hb,m,k⟩ := r.in_measurable_frame c (fun x => (charts x).meas)
  exact ⟨b,hb,m,center_turn hb c,chart_turn hb charts,k⟩

#print axioms center_turn
#print axioms chart_turn
#print axioms Resolution.recentered
end
end Bolza.Quasi.Surface
