import RPolarSupport
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.LIntegral

/-! The angular convention for the spectral patch is (0, 2π], while
the polar change of variables uses (-π, π). Translating by π negates
the point of the disk, and negation preserves Euclidean area. -/
namespace Klein.Stability.Tiles.Triangulation
open Real MeasureTheory ComplexTest
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

private def polarBox := Set.Ioc (0 : ℝ) 0.753 ×ˢ Set.Ioo (0 : ℝ) (2*π)

private theorem rectangle_eq : polarRectangle = volume.restrict polarBox := by
  rw [polarRectangle, ← restrict_Ioo_eq_restrict_Ioc (a:=0) (b:=2*π), Measure.prod_restrict]
  rfl

private theorem shifted_box (p : ℝ × ℝ) :
    p + (0,π) ∈ polarBox ↔ p ∈ Complex.polarCoord.target ∧ p.1 ≤ 0.753 := by
  simp only [polarBox,Set.mem_prod,Set.mem_Ioc,Set.mem_Ioo,Prod.fst_add,Prod.snd_add,
    add_zero,Complex.polarCoord_target,Set.mem_Ioi]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,by linarith only [c],by linarith only [d]⟩,b⟩
  · rintro ⟨⟨a,c,d⟩,b⟩
    exact ⟨⟨a,b⟩,by linarith only [c],by linarith only [d]⟩

private theorem shifted_circle (p : ℝ × ℝ) :
    circleMap 0 (p + (0,π)).1 (p + (0,π)).2 = -Complex.polarCoord.symm p := by
  simp only [Prod.fst_add,Prod.snd_add,add_zero,circleMap_zero,Complex.ofReal_add,
    add_mul,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg,mul_one]
  simp only [Complex.exp_mul_I,
    Complex.polarCoord_symm_apply,Complex.ofReal_cos,Complex.ofReal_sin,mul_neg,mul_one]

theorem euclid_area_measurable (E : Set ℂ) (hc : MeasurableSet E)
    (h : E ⊆ _root_.Metric.closedBall (0:ℂ) 0.753) :
    hyperbolicPatch E = ∫⁻ z in E, ENNReal.ofReal (4/(1-‖z‖^2)^2) ∂volume := by
  let f := fun z : ℂ => ENNReal.ofReal (4/(1-‖z‖^2)^2)
  have hb : MeasurableSet polarBox := measurableSet_Ioc.prod measurableSet_Ioo
  rw [hyperbolicPatch,Measure.map_apply polar_measurable hc,polarArea,
    withDensity_apply _ (polar_measurable hc),← lintegral_indicator (polar_measurable hc),
    rectangle_eq,← lintegral_indicator hb,← lintegral_add_right_eq_self _ (0,π)]
  rw [← lintegral_indicator hc f,← lintegral_neg_eq_self (E.indicator f),
    ← Complex.lintegral_comp_polarCoord_symm,
    ← lintegral_indicator _root_.polarCoord.open_target.measurableSet]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ _root_.polarCoord.target
  · have a : 0 < p.1 := hp.1
    have n : ‖-Complex.polarCoord.symm p‖ = p.1 := by
      rw [norm_neg,Complex.norm_polarCoord_symm,abs_of_pos a]
    rw [Set.indicator_of_mem hp,smul_eq_mul]
    by_cases u : p.1 ≤ 0.753
    · rw [Set.indicator_of_mem ((shifted_box p).mpr ⟨hp,u⟩)]
      have eq : p + (0,π) ∈ (fun q : ℝ × ℝ => circleMap 0 q.1 q.2) ⁻¹' E ↔
          -Complex.polarCoord.symm p ∈ E := by
        rw [Set.mem_preimage, shifted_circle]
      by_cases e : -Complex.polarCoord.symm p ∈ E
      · rw [Set.indicator_of_mem (eq.mpr e),Set.indicator_of_mem e]
        dsimp [f,volumeFactor]
        rw [n,← ENNReal.ofReal_mul a.le]
        congr 1
        ring
      · rw [Set.indicator_of_not_mem (mt eq.mp e),Set.indicator_of_not_mem e,mul_zero]
    · have ne : -Complex.polarCoord.symm p ∉ E := by
        intro m
        have b := h m
        rw [Metric.mem_closedBall,dist_zero_right,n] at b
        exact u b
      rw [Set.indicator_of_not_mem (fun m => u ((shifted_box p).mp m).2),
        Set.indicator_of_not_mem ne,mul_zero]
  · rw [Set.indicator_of_not_mem (fun m => hp ((shifted_box p).mp m).1),
      Set.indicator_of_not_mem hp]

theorem euclid_area (E : Set ℂ) (hc : IsCompact E)
    (h : E ⊆ _root_.Metric.closedBall (0:ℂ) 0.753) :
    hyperbolicPatch E = ∫⁻ z in E, ENNReal.ofReal (4/(1-‖z‖^2)^2) ∂volume :=
  euclid_area_measurable E hc.measurableSet h

#print axioms euclid_area

end
end Klein.Stability.Tiles.Triangulation

