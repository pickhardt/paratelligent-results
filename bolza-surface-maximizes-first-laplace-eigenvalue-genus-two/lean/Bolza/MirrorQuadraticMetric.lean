import MirrorQuadraticLens
import MirrorMathGeometry

/-! Quadratic pullback and metric estimates in the two disk coordinates.
The Poincaré line element is 2 |dw| / (1 - |w|²). A quadratic
differential on a unit tangent therefore costs at most a quarter of
the modulus of its coefficient. -/
namespace Bolza.Mirror.Q
noncomputable section
open Finset
set_option maxHeartbeats 2000000

variable {w : ℂ}

/-- Every row is the pullback of the original polynomial by the chart. -/
theorem pullback (i : ℕ) (hw : ‖w‖ < 1) :
    atlas i w = (if i=0 then Radial.q₁ (mobius w) else
      if i=1 then Radial.q₂ (mobius w) else Radial.q₃ (mobius w)) *
        (deriv mobius w)^2 := by
  rw [atlas_eval,(mobius_deriv hw).deriv,div_pow,← pow_mul]
  push_cast
  rfl

theorem chart_bounds (hw : ‖w‖ < 1)
    (h : ‖mobius w‖^2 ≤ 0.23) (k : ‖mobius (-star w)‖^2 ≤ 0.23) :
    (∑ i ∈ range 3, ‖error i w‖ / 4) ≤ 1/10^11 :=
  overlap w ((inside_iff hw).mpr h) ((reflected_iff hw).mpr k)

/-- Metric norm of the difference of the two quadratic fields. -/
theorem metric (hw : ‖w‖ < 1)
    (h : ‖mobius w‖^2 ≤ 0.23) (k : ‖mobius (-star w)‖^2 ≤ 0.23) :
    (∑ i ∈ range 3, ‖error i w‖ * (1-‖w‖^2)^2 / 4) ≤ 1/10^11 := by
  have a : 0 ≤ 1-‖w‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw.le)
  have b : (1-‖w‖^2)^2 ≤ 1 := pow_le_one₀ a (sub_le_self _ (sq_nonneg _))
  apply le_trans _ (chart_bounds hw h k)
  exact sum_le_sum fun _ _ => div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) b) (by norm_num)

/-- Each component may be evaluated on a separate tangent of norm at most one. -/
theorem tangent (hw : ‖w‖ < 1)
    (h : ‖mobius w‖^2 ≤ 0.23) (k : ‖mobius (-star w)‖^2 ≤ 0.23)
    (u : ℕ → ℂ) (hu : ∀ i < 3, Tangent (mobius w) (deriv mobius w * u i)) :
    (∑ i ∈ range 3, ‖error i w * (u i)^2‖) ≤ 1/10^11 := by
  apply le_trans _ (metric hw h k)
  apply sum_le_sum
  intro i hi
  have ht : 2 * ‖u i‖ ≤ 1 - ‖w‖^2 := (tangent_iff hw).mpr (hu i (mem_range.mp hi))
  have b : ‖u i‖^2 ≤ (1 - ‖w‖^2)^2/4 := by
    linarith only [pow_le_pow_left₀ (by positivity) ht 2]
  rw [norm_mul,norm_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

#print axioms pullback
#print axioms metric
#print axioms tangent
end
end Bolza.Mirror.Q
