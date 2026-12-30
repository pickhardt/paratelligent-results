import RPolarSupport
import UTrial

/-! The sector mass in the trial coordinate. After dropping the null
angular seam we can integrate first in the radius. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Real MeasureTheory ComplexTest
open Column (t₀)
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

private theorem ray_mass {u : ℝ} (hu : 0 < u) (mu : u ≤ 0.753) :
    (∫⁻ r in Set.Ioc 0 u, ENNReal.ofReal (volumeFactor r)) =
      ENNReal.ofReal (2*u^2/(1-u^2)) := by
  have ne (r : ℝ) (hr : r ∈ Set.Icc 0 u) : 0 < 1 - r^2 := by
    nlinarith only [hr.1,hr.2,mu]
  have c : ContinuousOn volumeFactor (Set.Icc 0 u) :=
    (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (ne t ht).ne')
  have d : ∀ r ∈ Set.uIcc 0 u, HasDerivAt (fun t : ℝ => 2/(1-t^2)) (volumeFactor r) r := by
    rw [Set.uIcc_of_le hu.le]
    intro r hr
    convert (hasDerivAt_const r (2 : ℝ)).div (((hasDerivAt_id' r).pow 2).const_sub 1)
      (ne r hr).ne' using 1
    unfold volumeFactor
    ring
  have ci : IntervalIntegrable volumeFactor volume 0 u := c.intervalIntegrable_of_Icc hu.le
  have nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 u)] volumeFactor := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change (0:ℝ) ≤ volumeFactor r
    have := hr.1
    unfold volumeFactor
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal ci.1 nn,
      ← intervalIntegral.integral_of_le hu.le,intervalIntegral.integral_eq_sub_of_hasDerivAt d ci]
  congr 1
  have e := ne u ⟨hu.le,le_rfl⟩
  norm_num
  field_simp
  ring

theorem sector_fubini (compact : IsCompact sector) (R : ℝ → ℝ)
    (b : ∀ φ ∈ Set.Icc 0 t₀, 0 < R φ ∧ R φ ≤ 0.753)
    (c : ContinuousOn R (Set.Icc 0 t₀))
    (radial : ∀ r ∈ Set.Ioc (0:ℝ) 0.753, ∀ φ ∈ Set.Ioo (0:ℝ) (2*π),
      circleMap 0 r φ ∈ sector ↔ φ ≤ t₀ ∧ r ≤ R φ) :
    hyperbolicPatch sector = ENNReal.ofReal (∫ φ in (0:ℝ)..t₀, 2*R φ^2/(1-R φ^2)) := by
  let f := fun φ => 2*R φ^2/(1-R φ^2)
  have e (φ : ℝ) (h : φ ∈ Set.Icc 0 t₀) : 0 < 1-R φ^2 := by
    obtain ⟨v,w⟩ := b φ h
    nlinarith only [v,w]
  have ct : ContinuousOn f (Set.Icc 0 t₀) :=
    (continuousOn_const.mul (c.pow 2)).div (continuousOn_const.sub (c.pow 2))
      (fun φ h => (e φ h).ne')
  have t : 0 < t₀ := by unfold t₀; positivity
  have hi : IntervalIntegrable f volume 0 t₀ := ct.intervalIntegrable_of_Icc t.le
  have nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t₀)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    exact div_nonneg (by positivity) (e φ ⟨hφ.1.le,hφ.2⟩).le
  let S := (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) ⁻¹' sector
  let F := S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (volumeFactor p.1))
  have ms : MeasurableSet S := polar_measurable compact.measurableSet
  have mf : Measurable F := by
    apply Measurable.indicator _ ms
    unfold volumeFactor
    fun_prop
  have inc : Set.Ioc (0:ℝ) t₀ ⊆ Set.Ioo 0 (2*π) := by
    intro x hx
    exact ⟨hx.1,hx.2.trans_lt (by unfold t₀; linarith only [pi_pos])⟩
  rw [hyperbolicPatch,Measure.map_apply polar_measurable compact.measurableSet,polarArea,
    withDensity_apply _ ms,← lintegral_indicator ms,polarRectangle,
    ← restrict_Ioo_eq_restrict_Ioc (a:=0) (b:=2*π),lintegral_prod_symm' F mf]
  change _ = ENNReal.ofReal (∫ φ in (0:ℝ)..t₀, f φ)
  rw [intervalIntegral.integral_of_le t.le,ofReal_integral_eq_lintegral_ofReal hi.1 nn,
    ← Measure.restrict_restrict_of_subset inc,← lintegral_indicator measurableSet_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioo (Filter.Eventually.of_forall fun φ hφ => ?_)
  by_cases inside : φ ≤ t₀
  · have mem : φ ∈ Set.Ioc 0 t₀ := ⟨hφ.1,inside⟩
    obtain ⟨p,q⟩ := b φ ⟨hφ.1.le,inside⟩
    have sub : Set.Ioc (0:ℝ) (R φ) ⊆ Set.Ioc 0 0.753 := Set.Ioc_subset_Ioc le_rfl q
    rw [Set.indicator_of_mem mem]
    unfold f
    rw [← ray_mass p q,← Measure.restrict_restrict_of_subset sub,
      ← lintegral_indicator (s:=Set.Ioc 0 (R φ)) measurableSet_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc (Filter.Eventually.of_forall fun r hr => ?_)
    have eq : (r,φ) ∈ S ↔ r ∈ Set.Ioc 0 (R φ) := by
      change circleMap 0 r φ ∈ sector ↔ _
      rw [radial r hr φ hφ,Set.mem_Ioc]
      simp only [hr.1,inside,true_and]
    by_cases m : (r,φ) ∈ S
    · unfold F
      rw [Set.indicator_of_mem m,Set.indicator_of_mem (eq.mp m)]
    · unfold F
      rw [Set.indicator_of_not_mem m,Set.indicator_of_not_mem (mt eq.mpr m)]
  · have n : φ ∉ Set.Ioc 0 t₀ := fun h => inside h.2
    rw [Set.indicator_of_not_mem n]
    refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have e : (r,φ) ∉ S := fun h => inside ((radial r hr φ hφ).mp h).1
    exact Set.indicator_of_not_mem e _

#print axioms sector_fubini
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

