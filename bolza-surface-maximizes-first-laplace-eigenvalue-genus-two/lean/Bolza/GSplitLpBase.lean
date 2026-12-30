import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Continuous scalar fields as real L² vectors -/
namespace Bolza.Green
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem lp_inner_integral (f g : C(X,ℝ)) :
    ⟪ContinuousMap.toLp 2 μ ℝ f,ContinuousMap.toLp 2 μ ℝ g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ g] with x h k
  rw [h,k]
  exact mul_comm (g x) (f x)

theorem lp_integral_sq (f : C(X,ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,lp_inner_integral]
  simp only [pow_two]

theorem lp_comp (J : C(X,X)) (mp : MeasurePreserving J μ μ) (f : C(X,ℝ)) :
    ContinuousMap.toLp 2 μ ℝ (f.comp J) =
      Lp.compMeasurePreserving J mp (ContinuousMap.toLp 2 μ ℝ f) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (f.comp J),
    mp.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f),
    Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℝ f) mp] with x h k e
  rw [h,e,Function.comp_apply,k]
  rfl

#print axioms lp_inner_integral
#print axioms lp_integral_sq
#print axioms lp_comp
end
end Bolza.Green
