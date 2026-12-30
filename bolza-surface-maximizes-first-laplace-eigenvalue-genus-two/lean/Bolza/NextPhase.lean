import NextDeck
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Counterclockwise indexing of the side pairings

The disk action uses clockwise rotation. Conjugating its multiplier
gives the positive angular convention, with the same real offset. -/
namespace Bolza.Quasi.Mirrors.Oct
open Complex (I)
noncomputable section

private theorem turn :
    star (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1-I)) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four,star_mul',star_sub,star_one,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem phase (j : Fin 8) :
    dir (-j) =
      Complex.exp (((j.val : ℂ) * (Real.pi : ℂ) / 4) * I) * (axialOffset : ℂ) := by
  have h (n : ℕ) : star (spin^[n] (axialOffset : ℂ)) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) ^ n * (axialOffset : ℂ) := by
    induction n with
    | zero => rw [Function.iterate_zero_apply,pow_zero,one_mul]; exact Complex.conj_ofReal _
    | succ n ih =>
      rw [Function.iterate_succ_apply',spin,star_mul',turn,ih,pow_succ',mul_assoc]
  rw [← dir_star,dir,h,← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  congr 2
  ring

#print axioms phase
end
end Bolza.Quasi.Mirrors.Oct
