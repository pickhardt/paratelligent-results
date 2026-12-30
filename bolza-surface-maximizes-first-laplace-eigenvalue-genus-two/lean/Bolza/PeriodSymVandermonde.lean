import PeriodSymTurn
import Mathlib.Tactic.FinCases

/-! The four columns on the orbit form a Vandermonde matrix scaled by
the corresponding periods on the initial lifted circle. -/
namespace Bolza.PC
open Complex (I)
noncomputable section
set_option maxHeartbeats 600000

private theorem fourier (v : Fin 4 → ℂ)
    (m : ∀ k : Fin 4, ∑ j : Fin 4, v j * (I^j.val)^k.val = 0)
    (i : Fin 4) : v i = 0 := by
  have c : I^3 = -I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  have a := m 0
  have b := m 1
  have d := m 2
  have e := m 3
  norm_num [Fin.sum_univ_four,show (3:Fin 4).val = 3 by rfl,Complex.I_sq,c,show (-I)^3 = I by rw [neg_pow,c]; norm_num] at a b d e
  have f : v 1 = v 3 := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination b/2 - e/2
  fin_cases i
  · change v 0 = 0
    linear_combination a/4 + b/4 + d/4 + e/4
  · change v 1 = 0
    linear_combination a/4 - d/4 + f/2
  · change v 2 = 0
    linear_combination a/4 - b/4 + d/4 - e/4
  · change v 3 = 0
    linear_combination a/4 - d/4 - f/2

theorem circles_independent_iff :
    Cycle.Independent circles ↔ ∀ i : Fin 4, round.period i.val 0 ≠ 0 := by
  constructor
  · intro h i hzero
    apply LinearIndependent.ne_zero i h
    funext j
    rw [Cycle.reference,circles_period,hzero,mul_zero,Pi.zero_apply]
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have v : g i * round.period i.val 0 = 0 := by
      apply fourier (fun j => g j * round.period j.val 0) _ i
      intro k
      have hk := congrFun hg k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        Cycle.reference,circles_period] at hk
      apply mul_left_cancel₀ (pow_ne_zero k.val zeta_ne)
      rw [mul_zero,← hk,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    exact (mul_eq_zero.mp v).resolve_right (h i)

#print axioms circles_independent_iff
end
end Bolza.PC
