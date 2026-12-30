import RealConformal

/-! A nonzero covector of type (1,0) for a positive complex structure
has positive real determinant. This fixes the sign without a choice
of complex coordinates for the deformed structure. -/
namespace Bolza.Geo
open scoped ComplexConjugate
open Complex (I)
noncomputable section
set_option maxHeartbeats 2100000

private theorem covector_area (x y v w : ℂ) :
    (conj (x*v + conj y*conj v) * (x*w + conj y*conj w)).im =
      (‖x‖^2 - ‖y‖^2) * (conj v*w).im := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_im,Complex.add_re,
    Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re]
  ring

theorem positiveType (a c x y : ℂ)
    (pos : ∀ v : ℂ, v ≠ 0 → 0 < (conj v * (a*v + c*conj v)).im)
    (lin : ∀ v : ℂ, x * (a*v + c*conj v) + conj y * conj (a*v + c*conj v) =
      Complex.I * (x*v + conj y * conj v)) : (x = 0 ∧ y = 0) ∨ ‖y‖ < ‖x‖ := by
  have det (v : ℂ) (hv : v ≠ 0) (hn : x*v + conj y*conj v ≠ 0) : ‖y‖ < ‖x‖ := by
    have h := covector_area x y v (a*v + c*conj v)
    rw [lin, mul_left_comm, mul_comm (conj _), Complex.mul_conj,
      Complex.I_mul_im, Complex.ofReal_re, ← Complex.sq_norm] at h
    have gt : 0 < ‖x‖^2 - ‖y‖^2 :=
      pos_of_mul_pos_left (h ▸ pow_pos (norm_pos_iff.mpr hn) 2) (pos v hv).le
    exact lt_of_not_ge fun he => (not_le_of_gt (sub_pos.mp gt))
      (pow_le_pow_left₀ (norm_nonneg _) he 2)
  by_cases plus : x * 1 + conj y * conj (1:ℂ) = 0
  · by_cases minus : x * I + conj y * conj I = 0
    · simp only [map_one,mul_one] at plus
      rw [Complex.conj_I,mul_neg,← sub_eq_add_neg,← sub_mul] at minus
      have e := sub_eq_zero.mp ((mul_eq_zero.mp minus).resolve_right Complex.I_ne_zero)
      have hx : x = 0 := by linear_combination (plus + e) / 2
      exact Or.inl ⟨hx,by simpa [hx] using e.symm⟩
    · exact Or.inr (det I Complex.I_ne_zero minus)
  · exact Or.inr (det 1 one_ne_zero plus)

#print axioms positiveType
end
end Bolza.Geo
