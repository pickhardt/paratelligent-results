import GTensor
import WChange
import EighteenDensity

/-! # Pullback of the Dirichlet pairing

The cofactor matrix changes the sign of the anti-linear part of
the covector transformation. The two mixed terms cancel, leaving
the Jacobian times the pairing in the target chart. -/
namespace Bolza.Quasi.Surface.Change
open Deformation Green.Tensor
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000

private theorem cofactor (b k : ℂ) (hb : ‖b‖ < 1) :
    k + b * star k + S b (k + b * star k) = k - b * star k := by
  have d : 0 < 1 - ‖b‖^2 := by nlinarith [norm_nonneg b]
  have e : 1 - (‖b‖ : ℂ)^2 ≠ 0 := by exact_mod_cast d.ne'
  have n : b * star b = (‖b‖ : ℂ)^2 := Complex.mul_conj' b
  rw [S_formula,star_add,star_mul',star_star,← eq_sub_iff_add_eq',div_eq_iff e]
  linear_combination -2*k*n

private theorem cofactor_inner (b k j : ℂ) :
    ⟪k - b * star k, j + b * star j⟫_ℝ = (1 - ‖b‖^2) * ⟪k,j⟫_ℝ := by
  change ((j + b * star j) * star (k - b * star k)).re = (1 - ‖b‖^2) * (j * star k).re
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

private theorem scaled_inner (d k j : ℂ) :
    ⟪star d * k,star d * j⟫_ℝ = ‖d‖^2 * ⟪k,j⟫_ℝ := by
  change (star d * j * star (star d * k)).re = ‖d‖^2 * (j * star k).re
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

variable {X : Type} {p r : X → ℂ → X} {b : X → ℂ} {u f : X → ℝ}

theorem tensor_identity (change : Change p r b u) (hu : C2 p u) (hf : C2 p f) (x : X)
    (hb : ‖b x‖ < 1) :
    jac (b x) (u x) * ⟪grad r u x,grad r f x⟫_ℝ =
      ⟪grad p u x + S (b x) (grad p u x),grad p f x⟫_ℝ := by
  rw [change.covector hu,change.covector hf,cofactor _ _ hb,cofactor_inner,transformed,
    transformed,scaled_inner,change.factor_norm,jac,two_mul,Real.exp_add,sq (Real.exp _),mul_assoc]

#print axioms tensor_identity
end
end Bolza.Quasi.Surface.Change
