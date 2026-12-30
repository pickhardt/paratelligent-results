import NSlope

/-! # The first eigenvalue of a uniformized surface
The metric definition (Lipschitz functions, pointwise Lipschitz constant and
Hausdorff measure) and the definition by the Dirichlet form of the quotient
give the same number. -/
namespace Klein.Fuchs.Uniform
open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal
open Klein.Hexagonal (Test rayleigh candidates)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {Y : Type} [MetricSpace Y] {S : SurfaceGroup} {l : ℕ → ℝ} (e : Uniform Y S)

section
variable [MeasurableSpace Y] [BorelSpace Y]

/-- Integration over the surface, with the constant between area and Hausdorff measure. -/
theorem integrate (h : Closed S) (G : Loops S l) {c : ℝ≥0}
    (hm : Measure.map e.map (h.area G) = (c:ℝ≥0∞) • (μH[2] : Measure Y)) (F : Y → ℝ) :
    ∫ x, F (e.map x) ∂h.area G = c*∫ y, F y ∂μH[2] := by
  have me : MeasurableEmbedding e.map := (e.homeo h).measurableEmbedding
  rw [←me.integral_map,hm,integral_smul_measure]; rfl

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem slope_area (h : Closed S) (G : Loops S l) {f : Y → ℝ} (hf : Tame S (f ∘ e.map)) :
    ∫ x, Klein.Hexagonal.slope f (e.map x)^2 ∂h.area G = h.form G (f ∘ e.map) (f ∘ e.map) := by
  rw [show h.form G (f ∘ e.map) (f ∘ e.map) = _ from (localForm G h).energy _ hf]
  refine integral_congr_ae (almost_surface G h ?_)
  filter_upwards [hf.differentiable] with p hp
  exact (e.slope_gradient h G hp).trans (density_project G _ _).symm

theorem hausdorff_finite (h : Closed S) (G : Loops S l) {c : ℝ≥0} (hc : c ≠ 0)
    (hm : Measure.map e.map (h.area G) = (c:ℝ≥0∞) • (μH[2] : Measure Y)) : IsFiniteMeasure (μH[2] : Measure Y) := by
  haveI := h.finite G
  refine ⟨?_⟩
  have a : (c:ℝ≥0∞) * (μH[2] : Measure Y) univ < ⊤ := by
    have := congrArg (fun m : Measure Y => m univ) hm
    simp only [Measure.smul_apply,smul_eq_mul] at this
    rw [←this,Measure.map_apply e.map_cont.measurable MeasurableSet.univ]; exact measure_lt_top _ _
  refine lt_top_iff_ne_top.mpr fun t => ?_
  rw [t,ENNReal.mul_top (by simpa using hc)] at a
  exact lt_irrefl _ a

include e in
theorem candidates_eq (h : Closed S) (G : Loops S l) : candidates Y =
    {r | ∃ f, Tame S f ∧ (∫ x, f x ∂h.area G) = 0 ∧ (∫ x, (f x)^2 ∂h.area G) ≠ 0 ∧
      r = h.form G f f/∫ x, (f x)^2 ∂h.area G} := by
  obtain ⟨c,hc,hm⟩ := e.area_hausdorff h G
  haveI := e.hausdorff_finite h G hc hm
  haveI := h.compactSpace
  haveI : CompactSpace Y := (e.homeo h).compactSpace
  have c0 : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have cp : (0:ℝ) < c := lt_of_le_of_ne c.coe_nonneg (Ne.symm c0)
  have quotient (f : Y → ℝ) (hf : Tame S (f ∘ e.map)) :
      rayleigh f = h.form G (f ∘ e.map) (f ∘ e.map)/∫ x, ((f ∘ e.map) x)^2 ∂h.area G := by
    have a := e.integrate h G hm fun y => Klein.Hexagonal.slope f y^2
    have b := e.integrate h G hm fun y => f y^2
    rw [←e.slope_area h G hf,a]
    change _ = _/∫ x, f (e.map x)^2 ∂h.area G
    rw [b,mul_div_mul_left _ _ c0]; rfl
  ext r
  constructor
  · rintro ⟨f,t,rfl⟩
    obtain ⟨K,hK⟩ := t.lip
    have hf := e.tame_of_lipschitz hK
    refine ⟨f ∘ e.map,hf,?_,?_,quotient f hf⟩
    · exact (e.integrate h G hm f).trans (by rw [t.mean,mul_zero])
    · have := e.integrate h G hm fun y => f y^2
      exact fun z => (mul_pos cp t.positive).ne' (this.symm.trans z)
  · rintro ⟨u,hu,mean,mass,rfl⟩
    let f : Y → ℝ := u ∘ (e.homeo h).symm
    have fu : f ∘ e.map = u := by
      funext x; exact congrArg u ((e.homeo h).symm_apply_apply x)
    have hf : Tame S (f ∘ e.map) := by rwa [fu]
    obtain ⟨K,hK⟩ := e.lipschitz_of_tame h hf
    have cont {g : Y → ℝ} (hg : Continuous g) : Integrable g (μH[2] : Measure Y) :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    refine ⟨f,⟨⟨K,hK⟩,cont hK.continuous,cont (hK.continuous.pow 2),?_,?_,?_⟩,?_⟩
    · refine ⟨((Klein.Hexagonal.slope_measurable hK).pow_const 2).aestronglyMeasurable,
        hasFiniteIntegral_of_bounded (C := (K:ℝ)^2) (.of_forall fun y => ?_)⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Klein.Hexagonal.slope_nonneg f y) (Klein.Hexagonal.slope_le hK y) 2
    · have a := e.integrate h G hm f
      rw [show (∫ x, f (e.map x) ∂h.area G) = ∫ x, u x ∂h.area G from congrArg (fun g : S.Point → ℝ => ∫ x, g x ∂h.area G) fu,mean] at a
      exact (mul_eq_zero.mp a.symm).resolve_left c0
    · have a := e.integrate h G hm fun y => f y^2
      rw [show (∫ x, f (e.map x)^2 ∂h.area G) = ∫ x, u x^2 ∂h.area G from
        congrArg (fun g : S.Point → ℝ => ∫ x, g x^2 ∂h.area G) fu] at a
      refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun z => mass ?_
      rw [a,←z,mul_zero]
    · rw [quotient f hf,fu]
end

include e in
/-- The first eigenvalue of the metric space is that of the quotient. -/
theorem first_eq (h : Closed S) (G : Loops S l) : Klein.Hexagonal.first Y = h.first G := by
  borelize Y
  exact congrArg sInf (e.candidates_eq h G)

#print axioms first_eq
end
end Klein.Fuchs.Uniform
