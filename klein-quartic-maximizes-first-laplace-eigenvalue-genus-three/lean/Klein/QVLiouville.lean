import QDMeromorphic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville

/-! Entire functions of strictly sublinear growth are constant.
Here the three ends of the cyclic quotient are at 0, -1 and infinity.
The seventh-power bound excludes poles at both finite points and
forces the divided difference to tend to zero at infinity. -/
namespace Klein.Stability.Tiles.Triangulation
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 27000

private theorem small7 {l : Filter ℂ} (f : ℂ → ℂ) (g : ℂ → ℝ)
    (hg : Tendsto g l (𝓝 0)) (h : ∀ᶠ u in l, ‖f u‖ ^ 7 ≤ g u) :
    Tendsto f l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [h,hg.eventually_lt_const (pow_pos hε 7)] with u hb hu
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 7 hε.le (hb.trans_lt hu)

private theorem entire_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (differentiableOn_univ.mpr hf))

namespace Sublinear

variable (f : ℂ → ℂ) (C : ℝ)
  (hol : ∀ u : ℂ, u ≠ 0 → u+1 ≠ 0 → AnalyticAt ℂ f u)
  (growth : ∀ u : ℂ, u ≠ 0 → u+1 ≠ 0 →
    ‖f u‖ ^ 7 ≤ C * (1 + ‖u‖ ^ 6 + (‖u‖⁻¹)^6 + (‖u+1‖⁻¹)^6))

private def clear (u : ℂ) := u * (u+1) * f u

private def major (u : ℂ) := C * (‖u‖ * ‖u+1‖) *
  ((‖u‖ * ‖u+1‖)^6 * (1 + ‖u‖^6) + ‖u+1‖^6 + ‖u‖^6)

include growth in
private theorem estimate (u : ℂ) : ‖clear f u‖^7 ≤ major C u := by
  by_cases h : u = 0
  · simp [h,clear,major]
  by_cases k : u+1 = 0
  · simp [k,clear,major]
  have a := norm_ne_zero_iff.mpr h
  have b := norm_ne_zero_iff.mpr k
  rw [clear,norm_mul,norm_mul,mul_pow]
  apply (mul_le_mul_of_nonneg_left (growth u h k) (by positivity :
    (0:ℝ) ≤ (‖u‖ * ‖u+1‖)^7)).trans_eq
  unfold major
  field_simp
  ring

include hol growth in
private theorem entire : Differentiable ℂ (clear f) := by
  have reg (u : ℂ) (h : u ≠ 0) (k : u+1 ≠ 0) : DifferentiableAt ℂ (clear f) u :=
    (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul (hol u h k).differentiableAt
  intro u
  by_cases p : u = 0 ∨ u+1 = 0
  · apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ _).differentiableAt
    · rcases p with h|h
      · subst u
        have v : ∀ᶠ z in 𝓝 (0:ℂ), z+1 ≠ 0 :=
          (continuousAt_id.add_const 1).eventually_ne (by simp)
        filter_upwards [v.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z k hz
        exact reg z hz k
      · have n : u ≠ 0 := fun e => by simp [e] at h
        have v : ∀ᶠ z in 𝓝 u, z ≠ (0:ℂ) := continuousAt_id.eventually_ne n
        filter_upwards [v.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z k hz
        exact reg z k (fun e => (show z ≠ u from hz) (add_right_cancel (e.trans h.symm)))
    · have cm : Continuous (major C) := by unfold major; fun_prop
      have zero : clear f u = 0 ∧ major C u = 0 := by
        rcases p with h|h <;> simp [clear,major,h]
      rw [ContinuousAt,zero.1]
      apply small7 _ (major C) _ (Eventually.of_forall (estimate f C growth))
      exact zero.2 ▸ cm.continuousAt.tendsto
  push_neg at p
  exact reg u p.1 p.2

include hol growth in
theorem extend : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    ∀ u : ℂ, u ≠ 0 → u+1 ≠ 0 → F u = f u := by
  refine ⟨dslope (dslope (clear f) 0) (-1),
    entire_slope (entire_slope (entire f C hol growth) _) _, ?_⟩
  intro u h k
  have ne : u ≠ -1 := fun e => k (by simp [e])
  rw [dslope_of_ne _ ne,slope_def_field,dslope_of_ne _ h,slope_def_field,
    dslope_of_ne _ (by norm_num : (-1:ℂ) ≠ 0),slope_def_field,sub_neg_eq_add]
  simp only [clear,zero_mul,neg_add_cancel,mul_zero,sub_zero,zero_div]
  field_simp

private theorem away : ∀ᶠ u in cocompact ℂ, u ≠ 0 ∧ u+1 ≠ 0 := by
  filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact,
    (isCompact_singleton (x := (-1:ℂ))).compl_mem_cocompact] with u h k
  exact ⟨h,fun e => (show u ≠ -1 from k) (eq_neg_of_add_eq_zero_left e)⟩

private theorem inv_limit : Tendsto (fun u : ℂ => ‖u‖⁻¹) (cocompact ℂ) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop

include growth in
theorem decay : Tendsto (fun u => f u / u) (cocompact ℂ) (𝓝 0) := by
  have move : Tendsto (fun u : ℂ => u+1) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.addRight (1:ℂ)).map_cocompact.le
  have a := inv_limit
  have b : Tendsto (fun u : ℂ => ‖u+1‖⁻¹) (cocompact ℂ) (𝓝 0) := inv_limit.comp move
  apply small7 _ (fun u : ℂ => C * ((‖u‖⁻¹)^7 + ‖u‖⁻¹ + (‖u‖⁻¹)^13 +
    (‖u+1‖⁻¹)^6 * (‖u‖⁻¹)^7))
  · simpa using ((((a.pow 7).add a).add (a.pow 13)).add
      ((b.pow 6).mul (a.pow 7))).const_mul C
  filter_upwards [away] with u hu
  have h := norm_ne_zero_iff.mpr hu.1
  have k := norm_ne_zero_iff.mpr hu.2
  rw [norm_div,div_pow]
  apply (div_le_div_of_nonneg_right (growth u hu.1 hu.2) (by positivity :
    (0:ℝ) ≤ ‖u‖^7)).trans_eq
  field_simp
  ring

private theorem flat (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (d : Tendsto (fun u => F u / u) (cocompact ℂ) (𝓝 0)) (u : ℂ) (hu : u ≠ 0) :
    F u = F 0 := by
  have k : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv] using inv_limit
  have e : Tendsto (dslope F 0) (cocompact ℂ) (𝓝 0) := by
    have r := d.sub (k.const_mul (F 0))
    rw [mul_zero,sub_zero] at r
    apply r.congr'
    filter_upwards [away] with z hz
    rw [dslope_of_ne _ hz.1,slope_def_field,sub_zero,sub_div,div_eq_mul_inv (F 0)]
  have y := (entire_slope hF 0).apply_eq_of_tendsto_cocompact u e
  rw [dslope_of_ne _ hu,slope_def_field,sub_zero] at y
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp y).resolve_right hu)

end Sublinear

theorem sublinear (f : ℂ → ℂ) (C : ℝ)
    (hol : ∀ u : ℂ, u ≠ 0 → u+1 ≠ 0 → AnalyticAt ℂ f u)
    (growth : ∀ u : ℂ, u ≠ 0 → u+1 ≠ 0 →
      ‖f u‖ ^ 7 ≤ C * (1 + ‖u‖ ^ 6 + (‖u‖⁻¹)^6 + (‖u+1‖⁻¹)^6)) :
    ∀ u : ℂ, u ≠ 0 → u+1 ≠ 0 → f u = f 1 := by
  obtain ⟨F,hF,agree⟩ := Sublinear.extend f C hol growth
  have d : Tendsto (fun u => F u / u) (cocompact ℂ) (𝓝 0) := by
    apply (Sublinear.decay f C growth).congr'
    filter_upwards [Sublinear.away] with u h
    rw [agree u h.1 h.2]
  intro u h k
  rw [← agree u h k,← agree 1 one_ne_zero (by norm_num)]
  exact (Sublinear.flat F hF d u h).trans (Sublinear.flat F hF d 1 one_ne_zero).symm

#print axioms sublinear
end
end Klein.Stability.Tiles.Triangulation
