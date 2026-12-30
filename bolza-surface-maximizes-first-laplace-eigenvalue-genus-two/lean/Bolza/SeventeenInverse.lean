import SixteenSheets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Smooth inverse of the transition from Fermi coordinates

The metric is positive in both coordinate directions. Hence the
real derivative has trivial kernel and is invertible in dimension
two. The inverse function theorem supplies the local inverse. -/
namespace Bolza.Tube
open Filter Topology
noncomputable section

theorem metric_injective {L : ℂ →L[ℝ] ℂ} {K : ℝ} (hk : 0 < K)
    (metric : ∀ v : ℂ, ‖L v‖^2 = K^2 * v.re^2 + R^2 * v.im^2) :
    Function.Injective L := by
  intro x y h
  have m := metric (x-y)
  rw [map_sub, h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at m
  have hr : 0 < R := by norm_num [R]
  apply sub_eq_zero.mp
  apply Complex.ext
  · change (x-y).re = 0
    by_contra n
    exact ne_of_gt (add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos hk) (sq_pos_of_ne_zero n))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) m.symm
  · change (x-y).im = 0
    by_contra n
    exact ne_of_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero n))) m.symm

theorem smooth_inverse (f : ℂ → ℂ) (h : ContDiffAt ℝ 1 f 0) (z : f 0 = 0)
    {K : ℝ} (hk : 0 < K)
    (metric : ∀ v : ℂ, ‖fderiv ℝ f 0 v‖^2 = K^2 * v.re^2 + R^2 * v.im^2) :
    ∃ b : ℂ → ℂ, b 0 = 0 ∧ ContDiffAt ℝ 1 b 0 ∧ ∀ᶠ w in 𝓝 (0:ℂ), f (b w) = w := by
  let D := (fderiv ℝ f 0).toLinearMap
  have inj : Function.Injective D := metric_injective hk metric
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective D ⟨inj,LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv
  have d : HasFDerivAt f (e : ℂ →L[ℝ] ℂ) 0 := (h.differentiableAt le_rfl).hasFDerivAt
  have a := h.localInverse_apply_image d le_rfl
  have b := h.to_localInverse d le_rfl
  have c := (h.hasStrictFDerivAt' d le_rfl).eventually_right_inverse
  rw [z] at a b c
  exact ⟨_,a,b,c⟩

#print axioms smooth_inverse
end
end Bolza.Tube
