import GSplitLpBase
import EighteenMassBase

/-! # Realizing the area pairing and signed pullback by L² operations -/
namespace Bolza.Green
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem lp_area_sq (f : C(X,ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖^2 = MassField.areaInt μ (f^2) :=
  lp_integral_sq μ f

theorem lp_part (J : C(X,X)) (mp : MeasurePreserving J μ μ) (s : ℝ) (f : C(X,ℝ)) :
    ContinuousMap.toLp 2 μ ℝ (MassField.part J s f) =
      (2:ℝ)⁻¹ • (ContinuousMap.toLp 2 μ ℝ f + s •
        Lp.compMeasurePreserving J mp (ContinuousMap.toLp 2 μ ℝ f)) := by
  rw [MassField.part,map_smul,map_add,map_smul,lp_comp μ J mp]

#print axioms lp_area_sq
#print axioms lp_part
end
end Bolza.Green
