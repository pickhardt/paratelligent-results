import XOrtho
import XMask

/-! # Energy of the restricted trial column
The bank traces are L² classes. Their equality to the smooth chart values
is used only after restriction to each chosen arc, where almost-everywhere
agreement suffices. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

set_option synthInstance.maxHeartbeats 150000

theorem norm_trial (x : Bundle)
    (h : ∀ (b : Fin 36) (n : Bool) (i : Fin 8), ∀ᵐ y ∂volume.restrict Atlas.interval,
      x n i (port b).2 (onPort b y) =
        (Glass.gauge b y : ℂ) * chartRead trialField b n i y) :
    ‖keepBlock x‖^2 = ∫ p, Tiles.gradient (sidePoint p) ∂σ := by
  have a : Integrable (fun p => Tiles.gradient (sidePoint p)) ν :=
    (trial_gradient_cont.comp sidePoint_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [restrict_energy,σ_integral _ trial_gradient_cont,
    sum_picked _ (energy_integrable x),
    sum_picked (fun _ p => Tiles.gradient (sidePoint p)) (fun _ => a)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet Atlas.interval from measurableSet_Icc),
    ae_all_iff.mpr (h b false),ae_all_iff.mpr (h b true)] with y hy t n
  simp only [picked,t,n,chart_energy,sidePoint_onPort _ hy]

#print axioms norm_trial

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

