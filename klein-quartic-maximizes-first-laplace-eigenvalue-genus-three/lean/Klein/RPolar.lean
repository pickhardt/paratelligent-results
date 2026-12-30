import RPolarSupport

/-! The area inequality for a measurable parametrization is just
domination of its pushforward. The radial formula follows from Fubini
on the weighted rectangle. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000
open Real MeasureTheory ComplexTest Filter


variable {S : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  {μ : Measure S} [IsFiniteMeasure μ]

private theorem polar_integral (g : ℝ × ℝ → ℝ) (h : Integrable g polarArea) :
    Integrable (fun u => volumeFactor u.1 * g u) polarRectangle ∧
      (∫ p, g p ∂polarArea) = ∫ p, volumeFactor p.1 * g p ∂polarRectangle := by
  let d (u : ℝ × ℝ) := ENNReal.ofReal (volumeFactor u.1)
  have md : Measurable d := by
    unfold d volumeFactor
    fun_prop
  have fd : ∀ᵐ u ∂polarRectangle, d u < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have a : (fun u => (d u).toReal • g u) =ᵐ[polarRectangle]
      (fun u => volumeFactor u.1 * g u) := by
    filter_upwards [polar_nonnegative] with u hu
    unfold d
    rw [ENNReal.toReal_ofReal hu,smul_eq_mul]
  exact ⟨((integrable_withDensity_iff_integrable_smul' md fd).mp h).congr a,
    (integral_withDensity_eq_integral_toReal_smul md fd g).trans (integral_congr_ae a)⟩

theorem polar_formula (p : ℂ → S) (mp : Measurable p)
    (le : Measure.map p hyperbolicPatch ≤ μ) (h : S → ℝ)
    (ch : Continuous h) (nh : ∀ y, 0 ≤ h y) :
    IntervalIntegrable (fun r => volumeFactor r * ringMean p h r) volume 0 0.753 ∧
    (∫ r in (0:ℝ)..0.753, volumeFactor r * ringMean p h r) ≤ ∫ y, h y ∂μ := by
  let v (u : ℝ × ℝ) := p (circleMap 0 u.1 u.2)
  have mv : Measurable v := mp.comp polar_measurable
  rw [hyperbolicPatch,Measure.map_map mp polar_measurable] at le
  change Measure.map v polarArea ≤ μ at le
  have ih : Integrable h μ :=
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mh := (ih.mono_measure le).aestronglyMeasurable
  have i := (integrable_map_measure mh mv.aemeasurable).mp (ih.mono_measure le)
  obtain ⟨ia,ea⟩ := polar_integral (h ∘ v) i
  let f := fun q : ℝ × ℝ => volumeFactor q.1 * (h ∘ v) q
  let t := volume.restrict (Set.Ioc (0:ℝ) (2*π))
  let s := volume.restrict (Set.Ioc (0:ℝ) 0.753)
  change Integrable f (s.prod t) at ia
  have e : (fun r => volumeFactor r * ringMean p h r) =
      (fun r => ∫ a, f (r,a) ∂t) := by
    funext r
    rw [ringMean,intervalIntegral.integral_of_le (by positivity),←integral_const_mul]
    rfl
  constructor
  · rw [e,intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ia.integral_prod_left
  · apply le_trans _ (integral_mono_measure le (Eventually.of_forall nh) ih)
    rw [integral_map mv.aemeasurable mh]
    change _ ≤ ∫ q, (h ∘ v) q ∂polarArea
    rw [ea,intervalIntegral.integral_of_le (by norm_num)]
    change (∫ r, volumeFactor r * ringMean p h r ∂s) ≤ ∫ q, f q ∂s.prod t
    rw [integral_prod f ia]
    exact le_of_eq (congrArg (fun g => ∫ r, g r ∂s) e)

#print axioms polar_formula
end
end Klein.Stability.Tiles.Triangulation
