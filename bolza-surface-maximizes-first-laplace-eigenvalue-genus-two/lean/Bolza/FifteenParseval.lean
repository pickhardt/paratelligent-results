import FifteenSphereDefs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Parseval identity for homogeneous binary forms

Expanding the squared modulus before integrating leaves one diagonal
term per coefficient. Its denominator is the corresponding binomial
coefficient times the dimension of the space of forms.
-/
namespace Bolza.Crossing
open MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 2000000

private theorem diagonal_expansion (D : ℕ) (c : ℕ → ℂ) (u v : ℂ) (r : ℝ) :
    ((r * ‖form D c u v‖^2 : ℝ) : ℂ) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (D+1),
        c i * star (c j) * ((r:ℂ) * mixed D i j u v) := by
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
    form, star_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [star_mul, mixed]
  ring

theorem Orthogonal.norm {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ρ : Ω → ℝ} {u v : Ω → ℂ} (s : Orthogonal ν ρ u v) (D : ℕ) (c : ℕ → ℂ) :
    Integrable (fun x => ρ x * ‖form D c (u x) (v x)‖^2) ν ∧
      (∫ x, ρ x * ‖form D c (u x) (v x)‖^2 ∂ν) = bomb D c / ((D:ℝ)+1) := by
  let term (i j : ℕ) (x : Ω) := c i * star (c j) * ((ρ x:ℂ) * mixed D i j (u x) (v x))
  have ht (i : ℕ) (hi : i ∈ range (D+1)) (j : ℕ) (hj : j ∈ range (D+1)) :
      Integrable (term i j) ν :=
    (s.int D i j (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))).const_mul _
  have hr (i : ℕ) (hi : i ∈ range (D+1)) :
      Integrable (fun x => ∑ j ∈ range (D+1), term i j x) ν :=
    integrable_finset_sum _ (ht i hi)
  constructor
  · have h : Integrable (fun x => ((ρ x * ‖form D c (u x) (v x)‖^2 : ℝ) : ℂ)) ν := by
      simp_rw [diagonal_expansion]
      exact integrable_finset_sum _ hr
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h.re
  · apply Complex.ofReal_inj.mp
    rw [← integral_complex_ofReal]
    simp_rw [diagonal_expansion]
    rw [integral_finset_sum _ hr, bomb, sum_div, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i hi
    rw [integral_finset_sum _ (ht i hi), sum_eq_single_of_mem i hi]
    · unfold term
      rw [integral_const_mul, s.gram D i i (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hi)), if_pos rfl, Complex.star_def, Complex.mul_conj']
      push_cast
      rw [← mul_div_assoc, mul_one, div_div, mul_comm ((D:ℂ)+1)]
    · intro j hj hji
      unfold term
      rw [integral_const_mul, s.gram D i j (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hj)), if_neg hji.symm, mul_zero]

#print axioms Orthogonal.norm
end
end Bolza.Crossing
