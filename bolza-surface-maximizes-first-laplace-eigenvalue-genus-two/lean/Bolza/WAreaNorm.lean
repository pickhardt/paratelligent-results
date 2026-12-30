import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # An L² majorant for a local pointwise error

Taking the norm of a section loses its phase. This lets us add a scalar
uniform comparison error before restricting to the chart. -/
namespace Bolza.Disk
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem l2_majorant (vol : μ.real Set.univ = 4*Real.pi)
    (v : Lp ℂ 2 μ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun x => (‖v x‖+b)^2) μ ∧
      (∫ x, (‖v x‖+b)^2 ∂μ) ≤ (‖v‖+Real.sqrt (4*Real.pi)*b)^2 := by
  have hm : MemLp (fun x => ‖v x‖) 2 μ := (Lp.memLp v).norm
  have hc : MemLp (fun _x : X => b) 2 μ := memLp_const b
  let V := hm.toLp (fun x => ‖v x‖)
  let B := hc.toLp (fun _x => b)
  have ve : (V : X → ℝ) =ᵐ[μ] (fun x => ‖v x‖) := hm.coeFn_toLp
  have be : (B : X → ℝ) =ᵐ[μ] (fun _ => b) := hc.coeFn_toLp
  have hv : ‖V‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ve] with x hx
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  have hB : ‖B‖ ≤ Real.sqrt (4*Real.pi)*b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply le_of_eq
    calc
      _ = ∫ _x : X, b^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [be] with x hx
        rw [real_inner_self_eq_norm_sq,hx,Real.norm_eq_abs,abs_of_nonneg hb]
      _ = _ := by rw [integral_const,smul_eq_mul,vol]
  refine ⟨(hm.add hc).integrable_sq, ?_⟩
  calc
    _ = ‖V+B‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add V B,ve,be] with x e f g
      rw [real_inner_self_eq_norm_sq,e,Pi.add_apply,f,g,Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (norm_nonneg _) hb)]
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hv hB)) _

#print axioms l2_majorant
end
end Bolza.Disk
