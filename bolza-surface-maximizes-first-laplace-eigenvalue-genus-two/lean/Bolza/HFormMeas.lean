import HReadJet
import HSheetPart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Measurability of the two monic one-forms. The derivative at the
origin of the affine abscissa in a centered disk is twice the full
complex scale, including its phase. The derivative is a pointwise limit
of measurable slopes on the regular locus. -/
namespace Bolza.Crossing
open MeasureTheory Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

private theorem slope_meas {A : Type} [MeasurableSpace A] {F : A → ℂ → ℂ} {g : A → ℂ}
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => F x z))
    (d : ∀ x, HasDerivAt (F x) (g x) 0) : Measurable g := by
  classical
  let R := fun z x => slope (F x) 0 z
  have mr : ∀ᶠ z in 𝓝[≠] (0:ℂ), Measurable (R z) := by
    filter_upwards [m.filter_mono nhdsWithin_le_nhds] with z hz
    simp only [R,slope_def_field]
    exact (hz.sub m.self_of_nhds).div_const _
  let S := fun z => if Measurable (R z) then R z else fun _ => (0:ℂ)
  have ms (z : ℂ) : Measurable (S z) := by
    unfold S
    split
    · assumption
    · exact measurable_const
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℂ)) ms
  refine Tendsto.congr' (f₁ := R) ?_ ?_
  · filter_upwards [mr] with z hz
    exact (if_pos hz).symm
  rw [tendsto_pi_nhds]
  exact fun x => hasDerivAt_iff_tendsto_slope.mp (d x)

private def ordinate (Y : Geo.Quintic) : Y.Curve → ℂ
  | none => 0
  | some u => u.val.2

private theorem ordinate_meas (Y : Geo.Quintic) : Measurable (ordinate Y) := by
  apply measurable_of_continuousOn_compl_singleton (none : Y.Curve)
  rintro (_|u) h
  · exact False.elim (h rfl)
  · apply ContinuousAt.continuousWithinAt
    rw [← Y.front_some u,← Y.front_open.continuousAt_iff]
    have e : ordinate Y ∘ Y.front = fun v => v.val.2 := by
      funext v
      rw [Function.comp_apply,Y.front_some]
      rfl
    rw [e]
    exact (continuous_snd.comp continuous_subtype_val).continuousAt

variable {X : Geo.Moduli} (M : Uniformized X) {t : M.Y.Curve → ℂ}
    (charts : AffineCharts M.cover M.Y.f M.Y.aff t)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z))

include charts in
theorem affine_derivative (z w : ℂ) (r : w^2 = M.Y.f z) (n : w ≠ 0) :
    HasDerivAt (Stereo.baseX M.Y ∘ M.cover (M.Y.aff (z,w)))
      (2 * t (M.Y.aff (z,w))) 0 := by
  obtain ⟨Z,y,a,o,d,e,_,_,sq,k⟩ := charts z w r n
  have l : ∀ᶠ v in 𝓝 z, (Stereo.baseX M.Y ∘ M.cover (M.Y.aff (z,w))) (Z v) = v := by
    filter_upwards [sq,k] with v hv eq
    rw [Function.comp_apply,eq,Stereo.graph_base hv]
  have dz : HasStrictDerivAt Z (deriv Z z) z := a.hasStrictFDerivAt.hasStrictDerivAt
  have inv := (dz.to_local_left_inverse d l).hasDerivAt
  rw [o] at inv
  rw [e,show (2:ℂ) * (2 * deriv Z z)⁻¹ = (deriv Z z)⁻¹ by field_simp]
  exact inv

private theorem regular_complement (Y : Geo.Quintic) :
    ∃ E : Set Y.Curve, E.Finite ∧ ∀ x ∉ E, ∃ z w : ℂ,
      w^2 = Y.f z ∧ w ≠ 0 ∧ x = Y.aff (z,w) := by
  have fs : {z | Y.f z = 0}.Finite := (Y.horner.count Y.simple).1
  refine ⟨_,(fs.image (fun z => Y.aff (z,0))).insert none,?_⟩
  rintro (_|⟨⟨z,w⟩,r⟩) hx
  · exact (hx (mem_insert _ _)).elim
  · change w^2 = Y.f z at r
    have e := Y.aff_eq (z,w) r
    refine ⟨z,w,r,?_,e.symm⟩
    intro a
    apply hx
    apply mem_insert_of_mem
    exact ⟨z,by change Y.f z = 0;rw [← r,a];norm_num,by rw [← a];exact e⟩

include charts m in
theorem measurable_affine_scale : Measurable t := by
  obtain ⟨E,fin,reg⟩ := regular_complement M.Y
  apply measurable_of_measurable_on_compl_finite E fin
  let F : ↥(Eᶜ) → ℂ → ℂ := fun x => Stereo.baseX M.Y ∘ M.cover x
  have mf : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => F x z) := by
    filter_upwards [m] with z h
    exact (Stereo.base_meas M.Y).comp (h.comp measurable_subtype_coe)
  have d (x : ↥(Eᶜ)) : HasDerivAt (F x) (2*t x) 0 := by
    obtain ⟨z,w,r,n,e⟩ := reg _ x.property
    unfold F
    rw [e]
    exact affine_derivative M charts z w r n
  have u : Measurable (fun x : ↥(Eᶜ) => 2*t x) := slope_meas mf d
  simpa only [Set.restrict,Function.comp_def,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    using u.div_const (2:ℂ)

include charts m in
theorem measurable_form (a : M.Y.Curve → ℂ) (i : Fin 2)
    (values : ∀ z w : ℂ, w^2 = M.Y.f z → w ≠ 0 →
      a (M.Y.aff (z,w)) = t (M.Y.aff (z,w)) * (if i = 0 then 1 else z) / w) :
    Measurable a := by
  obtain ⟨E,fin,reg⟩ := regular_complement M.Y
  apply measurable_of_measurable_on_compl_finite E fin
  have b : Measurable (fun x => if i = 0 then (1:ℂ) else Stereo.baseX M.Y x) := by
    by_cases h : i = 0
    · simp only [if_pos h]; exact measurable_const
    · simp only [if_neg h]; exact Stereo.base_meas M.Y
  have u := (((measurable_affine_scale M charts m).mul b).div (ordinate_meas M.Y)).comp
    (measurable_subtype_coe (p:=fun x => x ∈ Eᶜ))
  have e : Eᶜ.restrict a = fun x : ↥(Eᶜ) =>
      t x * (if i = 0 then 1 else Stereo.baseX M.Y x) / ordinate M.Y x := by
    funext x
    obtain ⟨z,w,r,n,h⟩ := reg _ x.property
    change a x = _
    rw [h,values z w r n,Stereo.graph_base r,M.Y.aff_eq (z,w) r]
    rfl
  rw [e]
  exact u

#print axioms measurable_affine_scale
#print axioms measurable_form
end
end Bolza.Crossing
