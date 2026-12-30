import ChartJensen
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt

/-! ChartMoments encodes its fourth moment bound as the norm of an
average of unit vectors. Any number in [0,1] is the squared norm
of the average of two conjugate unit vectors in the plane. This
adapter lets us supply a directly proved fourth moment inequality. -/
namespace Bolza.Crossing
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem average_of_unit_interval (r : ℝ) (hr : 0 ≤ r) (hle : r ≤ 1) :
    ∃ t : TensorAverage, ‖t.symm‖^2 = r := by
  let z : ℂ := ⟨Real.sqrt r, Real.sqrt (1-r)⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [z]
    rw [← sq, ← sq, Real.sq_sqrt hr, Real.sq_sqrt (by linarith : 0 ≤ 1-r)]
    ring
  let t : TensorAverage := {
    H := ℂ, n := 2, pos := by decide
    copy := fun i => if i = 0 then z else star z
    unit := fun i => by split <;> simp [hz] }
  refine ⟨t, ?_⟩
  have h : (t.symm : ℂ) = (Real.sqrt r : ℂ) := by
    change (↑(2:ℕ) : ℝ)⁻¹ • (∑ i : Fin 2, if i = 0 then z else star z) = _
    rw [Fin.sum_univ_two, if_pos rfl, if_neg (by decide : (1:Fin 2) ≠ 0)]
    apply Complex.ext <;> simp [z,Complex.real_smul]
    ring
  change ‖(t.symm : ℂ)‖^2 = r
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hr]

theorem average_of_bound (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c) (hle : r ≤ c) :
    ∃ t : TensorAverage, r = c * ‖t.symm‖^2 := by
  obtain ⟨t,h⟩ := average_of_unit_interval (r/c) (div_nonneg hr hc.le)
    ((div_le_one hc).mpr hle)
  exact ⟨t, by rw [h, mul_div_cancel₀ _ hc.ne']⟩

#print axioms average_of_bound
end
end Bolza.Crossing
