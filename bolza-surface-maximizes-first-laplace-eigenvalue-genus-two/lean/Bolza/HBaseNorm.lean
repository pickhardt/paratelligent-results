import HNormalize
import RealQuintic

/-! # The standard Bolza quintic is already normalized

The four nonzero finite branch values are fourth roots of unity.
Thus the original coordinate keeps the distinguished Bolza model
while satisfying the centered unit-radius normalization.
-/
namespace Bolza.Geo
noncomputable section
set_option Elab.async false

theorem normalized_base :
    (∃ b c l e : ℂ, Quintic.base.f = (Bolza.Quintic.mk b c l e 0 0 0).eval) ∧
    (∀ z, Quintic.base.f z = 0 → ‖z‖ ≤ 1) ∧
    ∃ z, ‖z‖ = 1 ∧ Quintic.base.f z = 0 := by
  refine ⟨⟨0,0,-1,0,?_⟩,?_,1,norm_one,by simp [Quintic.base]⟩
  · funext z
    simp only [Quintic.base,Bolza.Quintic.eval]
    ring
  · intro z hz
    have roots : z * (z^4 - 1) = 0 := by
      change z^5 - z = 0 at hz
      rw [← hz]
      ring
    rcases mul_eq_zero.mp roots with h | h
    · simp [h]
    · have t := congrArg norm (sub_eq_zero.mp h)
      rw [norm_pow,norm_one] at t
      by_contra! big
      exact (one_lt_pow₀ big (by decide : (4:ℕ) ≠ 0)).ne t.symm

#print axioms normalized_base
end
end Bolza.Geo
