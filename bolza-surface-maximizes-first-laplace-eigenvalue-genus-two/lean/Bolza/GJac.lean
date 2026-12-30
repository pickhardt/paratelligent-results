import GSplitLp
import EighteenDensity

/-! # Testing the conformal equation with the conformal factor -/
namespace Bolza.Green
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem integrand (u e : ℝ) (hu : 0 ≤ u) (he : e ≤ 0.287*0.04^2) :
    (1-(1-e)*Real.exp (2*u))*u ≤ e*u-2*(1-0.287*0.04^2)*u^2 := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u))
    (show 0 ≤ 1-e by linarith only [he])
  have k : 1-(1-e)*Real.exp (2*u) ≤ e-2*(1-0.287*0.04^2)*u := by
    linarith only [hh,mul_le_mul_of_nonneg_right he hu]
  linarith only [mul_le_mul_of_nonneg_right k hu]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u e m : C(X,ℝ)) (hu : ∀ x, 0 ≤ u x) (he : ∀ x, e x ≤ 0.287*0.04^2)
    (hm : ∀ x, m x = (1-e x)*Real.exp (2*u x))

local notation "L" => ContinuousMap.toLp 2 μ ℝ

include hu he hm in
theorem test_bound {t : ℝ} (cap : ‖L e‖ ≤ 0.535*t^2) :
    ⟪L (1-m), L u⟫_ℝ ≤ 0.535*t^2*‖L u‖ - 2*(1-0.287*0.04^2)*‖L u‖^2 := by
  have h : ⟪L (1-m), L u⟫_ℝ ≤ ⟪L e,L u⟫_ℝ - 2*(1-0.287*0.04^2)*‖L u‖^2 := by
    rw [lp_inner_integral,lp_inner_integral,lp_integral_sq,← integral_const_mul,
        ← integral_sub]
    · apply integral_mono
      · exact MassField.int μ ((1-m)*u)
      · exact MassField.int μ (e*u - (2*(1-0.287*0.04^2):ℝ) • u^2)
      · intro x
        change (1-m x)*u x ≤ _
        rw [hm]
        exact integrand _ _ (hu x) (he x)
    · exact MassField.int μ (e*u)
    · exact (MassField.int μ (u^2)).const_mul _
  exact h.trans (sub_le_sub ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right cap (norm_nonneg _))) le_rfl)

#print axioms test_bound
end
end Bolza.Green
