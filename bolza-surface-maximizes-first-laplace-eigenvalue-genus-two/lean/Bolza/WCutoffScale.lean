import WCutoff
import NineteenJet

/-! # Moving the scalar cutoffs into the centered unit disk

The scalar jets use the variable w = 2 z. Composing the actual
cutoff with this dilation doubles its gradient at the origin.
-/
namespace Bolza.Quasi.Weight
open Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

def dilate (a : ℂ → ℝ) (z : ℂ) := a (2 * z)

theorem dilate_cut {a : ℂ → ℝ} {j : Jet} (e : AtJet a j)
    (n : 0 ≤ j.v) (g : ‖j.g‖ ≤ 16) : Cut (dilate a) := by
  let S := (2:ℝ) • ContinuousLinearMap.id ℝ ℂ
  have ds : HasFDerivAt (dilate a) ((fderiv ℝ a 0).comp S) 0 := by
    have f : HasFDerivAt a (fderiv ℝ a 0) (S 0) := by
      rw [map_zero]; exact (e.1.differentiableAt (by norm_num)).hasFDerivAt
    have c := f.comp (0:ℂ) S.hasFDerivAt
    have u : dilate a = a ∘ S := by
      funext z
      simp [dilate,S,Complex.real_smul]
    exact u.symm ▸ c
  rw [← e.2] at n g
  refine ⟨?_,ds.differentiableAt,?_⟩
  · unfold dilate
    rw [mul_zero]
    exact n
  · rw [ds.fderiv]
    have t (z : ℂ) : (fderiv ℝ a 0).comp S z = (2:ℝ) * fderiv ℝ a 0 z := by
      change fderiv ℝ a 0 ((2:ℝ) • z) = _
      rw [map_smul,smul_eq_mul]
    rw [t,t]
    have scale : (⟨2 * fderiv ℝ a 0 1, 2 * fderiv ℝ a 0 Complex.I⟩ : ℂ) =
        (2:ℝ) • (chartJet a).g := by
      apply Complex.ext <;> simp [chartJet,dir,Complex.real_smul]
    rw [scale]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [g]

#print axioms dilate_cut
end
end Bolza.Quasi.Weight
