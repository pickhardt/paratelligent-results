import XSelect
import NTMetric

/-! # Restricting side data to the cut
The arclength density is strictly positive on every wall. In particular,
an a.e. statement on a bank restricts to an a.e. statement in its
interval coordinate. The sum formula counts each oriented bank once. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Klein.Column
open scoped Classical

def onPort (b : Fin 36) (y : ℝ) : Sides :=
  ((port b).1,if h : y ∈ Atlas.interval then ⟨y,h⟩ else ⟨0,by
    change (-1:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
    norm_num⟩)

theorem onPort_val (b : Fin 36) {y : ℝ} (h : y ∈ Atlas.interval) :
    onPort b y = ((port b).1,⟨y,h⟩) := by simp [onPort,h]

theorem onPort_sub (b : Fin 36) (y : Atlas.interval) :
    onPort b y = ((port b).1,y) := onPort_val b y.property

private theorem speed_pos (s : Wall) : 0 < ‖Slice.speed s‖ := by
  have p : 0 < edgeP := by linarith only [ep.1]
  have q : 0 < edgeQ := by linarith only [eqb.1]
  have r : 0 < geoRad := by linarith only [geoRadius.1]
  have a : 0 < Column.angle := by linarith only [edgeAngle.1]
  fin_cases s <;> simp [Slice.speed,norm_mul,Complex.norm_real,
    abs_of_pos p,abs_of_pos q,abs_of_pos r,abs_of_pos a] <;> positivity

theorem sideWeight_pos (p : Sides) : 0 < sideWeight p := by
  unfold sideWeight Atlas.density
  apply div_pos (speed_pos _)
  linarith only [(Atlas.conformal p.1.1 p.2 (abs_le.mpr p.2.property)).1]

theorem port_ae (P : Bool → Sides → Prop) (h : ∀ r, ∀ᵐ p ∂ν, P r p)
    (b : Fin 36) : ∀ᵐ y ∂volume.restrict Atlas.interval, P (port b).2 (onPort b y) := by
  have v := h (port b).2
  rw [ν,ae_withDensity_iff sideWeight_cont.measurable.ennreal_ofReal] at v
  have r := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod v) (port b).1
  rw [ae_restrict_iff_subtype (show MeasurableSet Atlas.interval from measurableSet_Icc)]
  filter_upwards [r] with y hy
  rw [onPort_sub]
  exact hy (ENNReal.ofReal_pos.mpr (sideWeight_pos _)).ne'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def picked (F : Bool → Sides → E) (b : Fin 36) (y : ℝ) : E :=
  Glass.jac b y • F (port b).2 (onPort b y)

theorem picked_on (F : Bool → Sides → E) (b : Fin 36) {y : ℝ} (h : y ∈ Atlas.interval) :
    picked F b y = Glass.jac b y • F (port b).2 ((port b).1,⟨y,h⟩) := by
  rw [picked,onPort_val _ h]

private theorem weighted_integrable (F : Sides → E) (h : Integrable F ν) :
    Integrable (fun p => sideWeight p • F p) (Measure.count.prod dy) := by
  rw [ν,integrable_withDensity_iff_integrable_smul' sideWeight_cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (sideWeight_nonneg _)] using h

theorem picked_integrable (F : Bool → Sides → E) (h : ∀ r, Integrable (F r) ν)
    (b : Fin 36) : IntervalIntegrable (picked F b) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  change IntegrableOn (picked F b) Atlas.interval volume
  rw [integrableOn_iff_comap_subtypeVal (show MeasurableSet Atlas.interval from measurableSet_Icc)]
  simp only [Function.comp_def,picked,onPort_sub]
  exact Measure.ae_count_iff.mp (weighted_integrable _ (h (port b).2)).prod_right_ae (port b).1

omit [NormedSpace ℝ E] in
private theorem count_port (f : Port → E) :
    (∑ r : Bool, ∑ e : Atlas.Bank, if (e,r) ∈ Set.range port then f (e,r) else 0) =
      ∑ b : Fin 36, f (port b) := by
  have e : (Finset.univ.filter (fun p : Port => p ∈ Set.range port)) = Finset.univ.image port := by
    ext p
    simp [Set.mem_range]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Port => if p ∈ Set.range port then f p else 0),
      ← Finset.sum_filter,e,sum_image port_inj.injOn]

variable [CompleteSpace E]

private def sliceVal (F : Bool → Sides → E) (p : Port) :=
  ∫ y : Atlas.interval, sideWeight (p.1,y) • F p.2 (p.1,y) ∂dy

private theorem selected_integral (F : Bool → Sides → E) (h : ∀ r, Integrable (F r) ν)
    (r : Bool) :
    (∫ p in {p | selected r p}, F r p ∂ν) =
      ∑ e : Atlas.Bank, if (e,r) ∈ Set.range port then sliceVal F (e,r) else 0 := by
  have i := weighted_integrable _ ((h r).indicator (selected_measurable r))
  rw [← integral_indicator (selected_measurable r),ν,
    integral_withDensity_eq_integral_toReal_smul sideWeight_cont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (sideWeight_nonneg _)]
  rw [integral_prod _ i,integral_count]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases b : (e,r) ∈ Set.range port
  · simp only [Set.indicator,Set.mem_setOf_eq,selected,b,if_true,sliceVal]
  · simp only [Set.indicator,Set.mem_setOf_eq,selected,b,if_false,smul_zero,integral_zero]

theorem sum_picked (F : Bool → Sides → E) (h : ∀ r, Integrable (F r) ν) :
    (∑ r : Bool, ∫ p in {p | selected r p}, F r p ∂ν) =
    ∑ b : Fin 36, ∫ t in (-1:ℝ)..1, picked F b t := by
  simp_rw [selected_integral F h]
  rw [count_port (sliceVal F)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
  change _ = ∫ t in Atlas.interval, picked F b t
  rw [← integral_subtype_comap (show MeasurableSet Atlas.interval from measurableSet_Icc)]
  simp only [picked,onPort_sub]
  rfl

#print axioms port_ae
#print axioms picked_integrable
#print axioms sum_picked


end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

