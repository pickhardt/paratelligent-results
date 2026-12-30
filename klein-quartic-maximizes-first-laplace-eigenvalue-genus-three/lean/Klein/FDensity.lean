import FQuantile

/-! # Exact integral transport to the weighted interval -/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Klein.Sys

def weight (K t : ℝ) := K * R * cosh (R*t)
theorem wt_cont (K : ℝ) : Continuous (weight K) :=
  continuous_const.mul (continuous_cosh.comp (continuous_const.mul continuous_id'))
theorem wt_pos {K : ℝ} (hk : 0 < K) (t : ℝ) : 0 ≤ weight K t :=
  (mul_pos (mul_pos hk radius_pos) (cosh_pos _)).le
def model (K : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun t => ENNReal.ofReal (weight K t))

theorem model_cdf {K t : ℝ} (hk : 0 < K) (ht : 0 ≤ t) :
    model K (Iic t) = ENNReal.ofReal (K*sinh (R * min t 1)) := by
  have e : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 (min t 1) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff,and_left_comm]
  have ht' := le_min ht zero_le_one
  have deriv (x : ℝ) : HasDerivAt (fun u => K*sinh (R*u)) (weight K x) x := by
    convert (((hasDerivAt_id' x).const_mul R).sinh.const_mul K) using 1
    unfold weight
    ring
  have hi := (wt_cont K).intervalIntegrable (μ:=volume) 0 (min t 1)
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x) hi
  simp only [mul_zero,sinh_zero,sub_zero,intervalIntegral.integral_of_le ht'] at ha
  rw [model,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,e,
    ← ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall (wt_pos hk)),ha]

namespace Profile
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ρ : X → ℝ} {K : ℝ} (h : Profile μ ρ K)

theorem push : μ.map h.q = model K := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply h.q_lip.continuous.measurable measurableSet_Iic]
  change μ {x | h.q x ≤ t} = _
  rcases lt_or_ge t 0 with neg|pos
  · have e : {x | h.q x ≤ t} = ∅ := eq_empty_of_forall_not_mem
      (fun x u => (not_le.mpr neg) ((h.q_range x).1.trans u))
    have f : Iic t ∩ Ioc 0 1 = ∅ := eq_empty_of_forall_not_mem
      (fun _ u => (not_lt_of_ge (u.1.trans neg.le)) u.2.1)
    rw [e,measure_empty,model,withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,f,Measure.restrict_empty,lintegral_zero_measure]
  have he : {x | h.q x ≤ t} = {x | h.q x ≤ min t 1} := by
    ext x
    simp [(h.q_range x).2]
  rw [model_cdf h.pos pos,he,← h.distribution ⟨le_min pos zero_le_one,min_le_right _ _⟩,
    ofReal_measureReal]

theorem integrate {g : ℝ → ℝ} (cg : Continuous g) :
    (∫ x, g (h.q x) ∂μ) = K*R * ∫ t in (0:ℝ)..1, g t * cosh (R*t) := by
  have m : Measurable (fun x => ENNReal.ofReal (weight K x)) := (wt_cont _).measurable.ennreal_ofReal
  rw [← integral_map_of_stronglyMeasurable h.q_lip.continuous.measurable cg.stronglyMeasurable,
    h.push,model,integral_withDensity_eq_integral_toReal_smul m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (wt_pos h.pos t),smul_eq_mul,weight]
  ring

end Profile
#print axioms Profile.integrate
end
end Klein.Hexagonal.Tubes
