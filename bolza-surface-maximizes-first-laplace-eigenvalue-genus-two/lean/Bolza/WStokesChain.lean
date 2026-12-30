import WBochnerDiff
import Mathlib.Tactic.LinearCombination

/-! # Transformation of the two Wirtinger derivatives

An oriented change of coordinates is holomorphic. Its derivative
multiplies the holomorphic component of a real differential, and its
conjugate multiplies the antiholomorphic component. -/
namespace Bolza.Poincare
open Complex
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {g u : ℂ → ℂ} {z : ℂ}

private theorem split_apply (B : ℂ →L[ℝ] ℂ) (a : ℂ) :
    B a = a.re * B 1 + a.im * B I := by
  have e : a = a.re • (1:ℂ) + a.im • I := by
    simp only [real_smul,mul_one,re_add_im]
  conv => lhs; rw [e]
  rw [map_add,map_smul,map_smul,real_smul,real_smul]

private theorem derivative_complex (hu : DifferentiableAt ℂ u z) (v : ℂ) :
    fderiv ℝ u z v = deriv u z * v := by
  rw [(hu.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ u z v = _
  rw [deriv,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

private theorem chain_apply (hu : DifferentiableAt ℂ u z)
    (hg : DifferentiableAt ℝ g (u z)) (v : ℂ) :
    fderiv ℝ (g ∘ u) z v = fderiv ℝ g (u z) (deriv u z * v) := by
  rw [fderiv_comp z hg (hu.restrictScalars ℝ),ContinuousLinearMap.comp_apply,
    derivative_complex hu]

theorem chain_hol (hu : DifferentiableAt ℂ u z) (hg : DifferentiableAt ℝ g (u z)) :
    D (-I) (g ∘ u) z = deriv u z * D (-I) g (u z) := by
  unfold D
  rw [chain_apply hu hg,chain_apply hu hg,mul_one,split_apply _ (deriv u z),
    split_apply _ (deriv u z * I),mul_I_re,mul_I_im,ofReal_neg]
  conv => rhs; lhs; rw [← re_add_im (deriv u z)]
  linear_combination ((deriv u z).im : ℂ) * fderiv ℝ g (u z) I * I_sq / 2

theorem chain_bar (hu : DifferentiableAt ℂ u z) (hg : DifferentiableAt ℝ g (u z)) :
    D I (g ∘ u) z = conj (deriv u z) * D I g (u z) := by
  unfold D
  rw [chain_apply hu hg,chain_apply hu hg,mul_one,split_apply _ (deriv u z),
    split_apply _ (deriv u z * I),mul_I_re,mul_I_im,ofReal_neg]
  conv => rhs; lhs; rw [← re_add_im (deriv u z),map_add,map_mul,conj_ofReal,conj_ofReal,conj_I]
  linear_combination ((deriv u z).im : ℂ) * fderiv ℝ g (u z) I * I_sq / 2

theorem hol_hol (hu : DifferentiableAt ℂ u z) : D (-I) u z = deriv u z := by
  unfold D
  rw [derivative_complex hu,derivative_complex hu]
  linear_combination -(deriv u z) * I_sq / 2

theorem bar_hol (hu : DifferentiableAt ℂ u z) : D I u z = 0 := by
  unfold D
  rw [derivative_complex hu,derivative_complex hu]
  linear_combination deriv u z * I_sq / 2

#print axioms chain_hol
#print axioms chain_bar
end
end Bolza.Poincare
