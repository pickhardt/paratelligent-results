import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Differentiating a smooth angular integral -/
namespace Bolza.Quasi.Surface.PolarDisk
open MeasureTheory Filter Topology Metric Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

def avg (f : ℝ → ℝ) := (∫ t in (0:ℝ)..2*π, f t) / (2*π)

theorem avg_deriv {F D : ℝ → ℝ → ℝ}
    (a : ∀ x, Continuous (F x)) (b : Continuous (Function.uncurry D))
    (c : ∀ x t, HasDerivAt (fun y => F y t) (D x t) x) (x : ℝ) :
    HasDerivAt (fun y => avg (F y)) (avg (D x)) x := by
  have comp := (isCompact_closedBall x (1:ℝ)).prod
    (isCompact_uIcc (a:=(0:ℝ)) (b:=2*π))
  obtain ⟨C,hC⟩ := comp.exists_bound_of_continuousOn b.continuousOn
  have t : Continuous (D x) := b.comp (continuous_const.prodMk continuous_id)
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=fun _ => C) (x₀:=x) (a:=(0:ℝ)) (b:=2*π) (μ:=volume)
    (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun y => (a y).aestronglyMeasurable)
    ((a x).intervalIntegrable _ _) t.aestronglyMeasurable
    (ae_of_all _ fun z hz y hy => hC (y,z)
      ⟨ball_subset_closedBall hy,uIoc_subset_uIcc hz⟩)
    intervalIntegrable_const (ae_of_all _ fun z _ y _ => c y z)
  exact hh.2.div_const _

theorem avg_period {F D : ℝ → ℝ}
    (d : ∀ t, HasDerivAt F (D t) t) (c : Continuous D) (e : F (2*π) = F 0) :
    avg D = 0 := by
  rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (c.intervalIntegrable _ _),e,sub_self,zero_div]

#print axioms avg_deriv
end
end Bolza.Quasi.Surface.PolarDisk
