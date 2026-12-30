import FifteenPochhammer
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-! # Holomorphic terms in the genus-two crossing equations

We work with complex jets in a common frame. The argument uses only
pointwise algebra, change of summation index and integration. It does
not require a choice of surface or an assertion of holomorphicity. -/
namespace Bolza.Crossing
open MeasureTheory
noncomputable section

variable {Ω : Type*}

/-- Rankin–Cohen bracket of two one-forms, expressed in their jets. -/
def B (j : ℕ) (u : Fin 2 → ℕ → Ω → ℂ) (α β : Fin 2) (x : Ω) : ℂ :=
  ∑ r ∈ Finset.range (j+1),
    (-1:ℂ)^r * ((j+1).choose r : ℂ) * ((j+1).choose (j-r) : ℂ) *
      u α r x * u β (j-r) x

theorem B_swap (j : ℕ) (u : Fin 2 → ℕ → Ω → ℂ) (α β : Fin 2) (x : Ω) :
    B j u β α x = (-1:ℂ)^j * B j u α β x := by
  unfold B
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have le : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have sign : (-1:ℂ)^(j-r) = (-1:ℂ)^j * (-1:ℂ)^r := by
    calc
      _ = (-1:ℂ)^(j-r) * ((-1:ℂ)^2)^r := by simp
      _ = (-1:ℂ)^j * (-1:ℂ)^r := by
        rw [← pow_mul, ← pow_add, ← pow_add, show j-r+2*r = j+r by omega]
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self le, sign]
  ring

theorem B_diag (j : ℕ) (hj : Odd j) (u : Fin 2 → ℕ → Ω → ℂ)
    (α : Fin 2) (x : Ω) : B j u α α x = 0 := by
  have e := B_swap j u α α x
  rw [hj.neg_one_pow, neg_one_mul] at e
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp e)

theorem B_zero (u : Fin 2 → ℕ → Ω → ℂ) (α β : Fin 2) (x : Ω) :
    B 0 u α β x = u α 0 x * u β 0 x := by simp [B]

/-- Normalizing factor for order j in Radcliffe's formula for one-forms. -/
def factor (j : ℕ) : ℝ := 2^j / rise (3 + (j:ℝ)) j

theorem factor_factorial (j : ℕ) :
    factor j = 2^j * (Nat.factorial (j+2) : ℝ) / (Nat.factorial (2*j+2) : ℝ) := by
  have nz : (Nat.factorial (j+2) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [factor, show 3 + (j : ℝ) = ((j+2+1 : ℕ) : ℝ) by push_cast; ring, rise_nat,
    show 2*j+2 = j+2+j by omega, ← Nat.factorial_mul_ascFactorial (j+2) j, Nat.cast_mul,
    mul_comm (Nat.factorial (j+2) : ℝ), mul_div_mul_right _ _ nz]

theorem factor_three : factor 3 = 1 / 42 := by
  norm_num [factor, rise, Finset.prod_range_succ]

theorem factor_five : factor 5 = 1 / 2970 := by
  norm_num [factor, rise, Finset.prod_range_succ]

variable [MeasurableSpace Ω]

/-- A pair of jets with finite bracket norms. At order zero the frame for
the one-forms is unitary, so their products need no extra metric weight. -/
structure JetPair (ν : Measure Ω) where
  u : Fin 2 → ℕ → Ω → ℂ
  w : ℕ → Ω → ℝ
  w_nonneg : ∀ j x, 0 ≤ w j x
  w_zero : ∀ x, w 0 x = 1
  integrable : ∀ j α β, Integrable (fun x => w j x * ‖B j u α β x‖ ^ 2) ν

namespace JetPair
variable {ν : Measure Ω} (P : JetPair ν)

def U (x : Ω) : ℝ := ‖P.u 0 0 x‖ ^ 2 + ‖P.u 1 0 x‖ ^ 2

def mass (j : ℕ) (α β : Fin 2) : ℝ :=
  ∫ x, P.w j x * ‖B j P.u α β x‖ ^ 2 ∂ν

def third : ℝ := Real.sqrt (P.mass 3 0 1)
def fifth : ℝ := Real.sqrt (P.mass 5 0 1)

/-- Ordered-pair sum with divisors 2(2+1) or 2(2−1). -/
def H (j : ℕ) : ℝ :=
  factor j ^ 2 * (∑ α : Fin 2, ∑ β : Fin 2, P.mass j α β) /
    (if j % 2 = 0 then 6 else 2)

theorem mass_nonneg (j : ℕ) (α β : Fin 2) : 0 ≤ P.mass j α β :=
  integral_nonneg fun x => mul_nonneg (P.w_nonneg j x) (sq_nonneg _)

theorem H_nonneg (j : ℕ) : 0 ≤ P.H j := by
  unfold H
  refine div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun α _ =>
    Finset.sum_nonneg fun β _ => P.mass_nonneg j α β)) ?_
  split <;> norm_num

theorem mass_swap (j : ℕ) (α β : Fin 2) : P.mass j β α = P.mass j α β := by
  unfold mass
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [B_swap j P.u α β x, norm_mul, norm_pow]
    simp

theorem mass_diag (j : ℕ) (hj : Odd j) (α : Fin 2) : P.mass j α α = 0 := by
  simp [mass, B_diag j hj]

theorem H_odd (j : ℕ) (hj : Odd j) : P.H j = factor j ^ 2 * P.mass j 0 1 := by
  have h : j % 2 ≠ 0 := by rw [Nat.odd_iff.mp hj]; decide
  simp only [H, Fin.sum_univ_two, P.mass_diag j hj, P.mass_swap j 0 1, if_neg h]
  ring

theorem H_three : P.H 3 = (P.third / 42)^2 := by
  rw [P.H_odd 3 (by decide), factor_three, third, div_pow, div_pow, Real.sq_sqrt (P.mass_nonneg ..)]
  ring

theorem H_five : P.H 5 = (P.fifth / 2970)^2 := by
  rw [P.H_odd 5 (by decide), factor_five, fifth, div_pow, div_pow, Real.sq_sqrt (P.mass_nonneg ..)]
  ring

private theorem expand (x : Ω) :
    P.U x ^ 2 =
      (P.w 0 x * ‖B 0 P.u 0 0 x‖ ^ 2 + P.w 0 x * ‖B 0 P.u 0 1 x‖ ^ 2) +
      (P.w 0 x * ‖B 0 P.u 1 0 x‖ ^ 2 + P.w 0 x * ‖B 0 P.u 1 1 x‖ ^ 2) := by
  simp only [U, P.w_zero, B_zero, norm_mul]
  ring

theorem integrable_sq : Integrable (fun x => P.U x ^ 2) ν := by
  simp_rw [P.expand]
  exact ((P.integrable 0 0 0).add (P.integrable 0 0 1)).add
    ((P.integrable 0 1 0).add (P.integrable 0 1 1))

theorem H_zero : 6 * P.H 0 = ∫ x, P.U x ^ 2 ∂ν := by
  have h0 : factor 0 = 1 := by simp [factor, rise]
  simp_rw [P.expand]
  rw [integral_add ((P.integrable 0 0 0).add'' (P.integrable 0 0 1))
      ((P.integrable 0 1 0).add'' (P.integrable 0 1 1)),
    integral_add (P.integrable 0 0 0) (P.integrable 0 0 1),
    integral_add (P.integrable 0 1 0) (P.integrable 0 1 1)]
  simp only [H, h0, Fin.sum_univ_two, mass, if_true]
  ring

theorem variance [IsProbabilityMeasure ν] (mean : (∫ x, P.U x ∂ν) = 2) :
    6 * P.H 0 - 4 = ∫ x, (P.U x - 2) ^ 2 ∂ν := by
  have hu : Integrable P.U ν := Integrable.of_integral_ne_zero (by rw [mean]; norm_num)
  have e (x : Ω) : (P.U x - 2) ^ 2 = P.U x ^ 2 - 4 * P.U x + 4 := by ring
  simp_rw [e]
  rw [P.H_zero, integral_add (P.integrable_sq.sub' (hu.const_mul 4)) (integrable_const _),
    integral_sub P.integrable_sq (hu.const_mul 4), integral_const_mul, mean, integral_const]
  norm_num
  ring

#print axioms H_nonneg
#print axioms H_zero
#print axioms H_three
#print axioms H_five
#print axioms variance
end JetPair
end
end Bolza.Crossing
