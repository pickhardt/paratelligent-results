import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # An annular area integral as a weighted integral of periods

The factor i z/|z| records the positive unit tangent. The polar Jacobian
supplies the missing factor of the radius. The inner integral is the
oriented circle integral, including the parametrization derivative.
-/
namespace Bolza.Geo
open Real Metric MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Annulus
variable {a b : ℝ}

private theorem polar (g : ℂ → ℂ) (ha : 0 < a) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, g z) =
      ∫ p in Icc a b ×ˢ Ioo (-π) π, (p.1:ℂ) * g (circleMap 0 p.1 p.2) := by
  let cut := {p : ℝ × ℝ | p.1 ∈ Icc a b}
  have h : MeasurableSet {z : ℂ | ‖z‖ ∈ Icc a b} := continuous_norm.measurable measurableSet_Icc
  have hm : MeasurableSet cut := measurable_fst measurableSet_Icc
  have e : (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ cut = Icc a b ×ˢ Ioo (-π) π := by
    ext ⟨r,t⟩
    exact ⟨fun u => ⟨u.2,u.1.2⟩, fun u => ⟨⟨ha.trans_le u.1.1,u.2⟩,u.1⟩⟩
  rw [← integral_indicator h,← Complex.integral_comp_polarCoord_symm,
    ← e,← setIntegral_indicator hm]
  change (∫ p in Ioi 0 ×ˢ Ioo (-π) π,
    p.1 • {z : ℂ | ‖z‖ ∈ Icc a b}.indicator g (Complex.polarCoord.symm p)) = _
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have v : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply,circleMap,zero_add,Complex.exp_mul_I,
      Complex.ofReal_cos,Complex.ofReal_sin]
  have eq : Complex.polarCoord.symm p ∈ {z : ℂ | ‖z‖ ∈ Icc a b} ↔ p ∈ cut := by
    simp only [mem_setOf_eq, Complex.norm_polarCoord_symm, abs_of_pos (show 0 < p.1 from hp.1)]
    rfl
  dsimp only
  by_cases k : p ∈ cut
  · rw [indicator_of_mem k,indicator_of_mem (eq.mpr k),v,Complex.real_smul]
  · rw [indicator_of_not_mem k,indicator_of_not_mem (mt eq.mp k),smul_zero]

private theorem shifted {K : ℂ → ℂ} {r : ℝ}
    (h : Continuous (fun t => K (circleMap 0 r t))) :
    (∫ t in Ioo (-π) π, circleMap 0 r t * Complex.I * K (circleMap 0 r t)) =
      ∮ z in C((0:ℂ),r), K z := by
  let g := fun t => circleMap 0 r t * Complex.I * K (circleMap 0 r t)
  have hg : Continuous g := ((continuous_circleMap _ _).mul continuous_const).mul h
  have v := intervalIntegral.integral_comp_add_right (a:= -π) (b:=0) g (2*π)
  have per (t : ℝ) : g (t+2*π) = g t := by unfold g; rw [periodic_circleMap 0 r t]
  simp_rw [per,show -π+2*π = π by ring,zero_add] at v
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  simp only [circleIntegral,deriv_circleMap,smul_eq_mul]
  change (∫ t in -π..π, g t) = ∫ t in (0:ℝ)..2*π, g t
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-π) 0)
      (hg.intervalIntegrable 0 π),v,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private theorem on_circle (ha : 0 < a) {r : ℝ} (hr : r ∈ Icc a b) (t : ℝ) :
    circleMap 0 r t ∈ {z : ℂ | ‖z‖ ∈ Icc a b} := by
  simpa only [Set.mem_setOf, norm_circleMap_zero, abs_of_nonneg (ha.le.trans hr.1)] using hr

private theorem polar_weight (ha : 0 < a) (w : ℝ → ℝ) (K : ℂ → ℂ) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, (w ‖z‖:ℂ) * z / ‖z‖ * Complex.I * K z) =
      ∫ p in Icc a b ×ˢ Ioo (-π) π,
        (w p.1 : ℂ) * (circleMap 0 p.1 p.2 * Complex.I * K (circleMap 0 p.1 p.2)) := by
  rw [polar _ ha]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo)
  intro p hp
  have hr : 0 < p.1 := ha.trans_le hp.1.1
  simp only [norm_circleMap_zero, abs_of_pos hr]
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp
  simp only [mul_assoc]

end Annulus

open Annulus

theorem polar_circles {a b : ℝ} (ha : 0 < a) (ab : a ≤ b)
    {w : ℝ → ℝ} {K : ℂ → ℂ} (hw : ContinuousOn w (Icc a b))
    (hK : ContinuousOn K {z : ℂ | ‖z‖ ∈ Icc a b}) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, (w ‖z‖:ℂ) * z / ‖z‖ * Complex.I * K z) =
      ∫ r in a..b, (w r : ℂ) * (∮ z in C((0:ℂ),r), K z) := by
  let g (p : ℝ × ℝ) :=
    (w p.1 : ℂ) * (circleMap 0 p.1 p.2 * Complex.I * K (circleMap 0 p.1 p.2))
  have hi : IntegrableOn g (Icc a b ×ˢ Ioo (-π) π) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) ?_) (Set.prod_mono (Subset.refl _) Ioo_subset_Icc_self)
    have cv : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by unfold circleMap; fun_prop
    have ck := hK.comp cv.continuousOn
      (show MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2)
        (Icc a b ×ˢ Icc (-π) π) {z : ℂ | ‖z‖ ∈ Icc a b} from fun p hp => on_circle ha hp.1 p.2)
    have cw := hw.comp continuous_fst.continuousOn
      (show MapsTo (@Prod.fst ℝ ℝ) (Icc a b ×ˢ Icc (-π) π) (Icc a b) from fun _ hp => hp.1)
    exact (Complex.continuous_ofReal.comp_continuousOn cw).mul
      ((cv.mul continuous_const).continuousOn.mul ck)
  rw [polar_weight ha,Measure.volume_eq_prod ℝ ℝ,setIntegral_prod _ hi,
    intervalIntegral.integral_of_le ab, integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have ck : Continuous (fun t => K (circleMap 0 r t)) :=
    hK.comp_continuous (continuous_circleMap 0 r) (on_circle ha (Ioc_subset_Icc_self hr))
  simp only [g,integral_const_mul,shifted ck]

#print axioms polar_circles
end
end Bolza.Geo
