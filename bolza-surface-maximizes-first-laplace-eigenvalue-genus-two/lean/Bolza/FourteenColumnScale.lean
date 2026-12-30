import FourteenRescale
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Real Jacobian of a complex dilation, followed by the coordinate
change on the two canonical forms. The factors cancel pointwise,
including at a branch value under Lean's convention for division. -/
namespace Bolza.Column
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1700000

def area (p : Quintic) (α β : ℂ) :=
  (∫ z : ℂ, ‖α+β*z‖^2 / ‖p.eval z‖)/(2*Real.pi)

private theorem dilation (f : ℂ → ℝ) {a : ℂ} (ha : a ≠ 0) :
    (∫ z, f z) = ∫ z, ‖a‖^2 * f (a*z) := by
  let b : ℂ := a / (‖a‖:ℂ)
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hn' : (‖a‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hb : b ≠ 0 := div_ne_zero ha hn'
  have hu : ‖b‖ = 1 := by
    unfold b
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg a),div_self hn]
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => b*z
      invFun := fun z => b⁻¹*z
      left_inv := fun z => inv_mul_cancel_left₀ hb z
      right_inv := fun z => mul_inv_cancel_left₀ hb z
      map_add' := fun z w => mul_add b z w
      map_smul' := fun r z => by simp [Complex.real_smul]; ring
      norm_map' := fun z => show ‖b*z‖ = ‖z‖ by rw [norm_mul,hu,one_mul] }
  have c (z : ℂ) : a*z = ‖a‖ • e z := by
    change a*z = ‖a‖ • (b*z)
    unfold b
    rw [Complex.real_smul,←mul_assoc,mul_div_cancel₀ _ hn']
  have u := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => f (‖a‖ • z))
  simp_rw [c]
  rw [integral_const_mul,u,Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=norm_nonneg a),
    Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero 2 hn)]

theorem area_scale (p : Quintic) (t σ τ υ u v : ℂ) (ht : t ≠ 0) (h : (t^2)^4 = -p.d) :
    area p (t^3*u) (t*v) = area (p.scaled (t^2) σ τ υ) u v := by
  unfold area
  rw [dilation _ (pow_ne_zero 2 ht)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [p.scaled_eval h (pow_ne_zero 2 ht) σ τ υ z,
    show t^3*u+t*v*(t^2*z) = t^3*(u+v*z) by ring,norm_mul,norm_mul]
  simp only [norm_pow]
  have ht' := norm_ne_zero_iff.mpr ht
  by_cases he : ‖(p.scaled (t^2) σ τ υ).eval z‖ = 0
  · simp [he]
  field_simp
  ring

#print axioms area_scale
end
end Bolza.Column
