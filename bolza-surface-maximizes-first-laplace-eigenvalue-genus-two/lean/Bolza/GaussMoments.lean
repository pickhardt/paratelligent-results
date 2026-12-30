import IntegralRule
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The nodes and weights are exact rationals. They need not be the exact
roots of any Legendre polynomial. An integer test bounds the error for
each of the 160 centered monomials. -/
namespace Bolza.Gauss
open MeasureTheory Set Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def n (i : Fin 80) := nodeN[i.val]!
def w (i : Fin 80) := weightN[i.val]!
noncomputable def node (i : Fin 80) : ℝ := (n i : ℝ) / den
noncomputable def weight (i : Fin 80) : ℝ := (w i : ℝ) / den

def numerator (k : ℕ) : ℤ := ∑ i : Fin 80, w i * (2*n i - den)^k

def residual (k : ℕ) : ℤ :=
  (1-(-1)^(k+1))*den^(k+1) - 2*((k:ℤ)+1)*numerator k

def modulus (k : ℕ) : ℤ := (2*den)^(k+1)*((k:ℤ)+1)

def test (k : ℕ) := decide (|residual k| * 10^46 ≤ modulus k)

theorem checked : (List.range 160).all test = true := by decide +kernel

theorem basic : (∀ i, 0 ≤ n i ∧ n i ≤ den ∧ 0 ≤ w i) ∧ (∑ i, w i) = den := by
  decide +kernel

theorem denPos : (0:ℝ) < den := by exact_mod_cast (show 0 < den by decide)

theorem inside (i : Fin 80) : node i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨l,u,_⟩ := basic.1 i
  exact ⟨div_nonneg (by exact_mod_cast l) denPos.le, (div_le_one denPos).mpr (by exact_mod_cast u)⟩

theorem nonneg (i : Fin 80) : 0 ≤ weight i :=
  div_nonneg (by exact_mod_cast (basic.1 i).2.2) denPos.le

theorem total : (∑ i, weight i) = 1 := by
  unfold weight
  rw [← sum_div,← Int.cast_sum,basic.2,div_self denPos.ne']

theorem centered (k : ℕ) :
    (∫ x in Icc (0:ℝ) 1, (x-1/2)^k) =
      (1-(-1)^(k+1)) / (2^(k+1)*((k:ℝ)+1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^k),integral_pow]
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,show (0:ℝ) - 1/2 = -1/2 by norm_num,
    div_pow,div_pow,one_pow,← sub_div]
  field_simp

private theorem ratio (k : ℕ) :
    (∑ i, weight i * (node i - 1/2)^k) = numerator k / ((den:ℝ)*(2*den)^k) := by
  rw [numerator,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  have d := denPos
  rw [weight,node,show (n i : ℝ)/den - 1/2 = (2*n i - (den:ℝ))/(2*den) by field_simp; ring]
  push_cast
  rw [div_pow,div_mul_div_comm]

theorem moment (k : ℕ) (hk : k < 160) :
    |(∫ x in Icc (0:ℝ) 1, (x-1/2)^k) -
      ∑ i, weight i * (node i - 1/2)^k| ≤ 1/10^46 := by
  have h := List.all_eq_true.mp checked k (List.mem_range.mpr hk)
  have t : (|(residual k:ℝ)| * 10^46 ≤ (modulus k:ℝ)) := by
    exact_mod_cast (of_decide_eq_true h : |residual k| * 10^46 ≤ modulus k)
  have hd := denPos
  have hm : 0 < (modulus k:ℝ) := by rw [modulus]; push_cast; positivity
  rw [centered,ratio]
  have id : (1-(-1:ℝ)^(k+1)) / (2^(k+1)*((k:ℝ)+1)) -
      numerator k / ((den:ℝ)*(2*den)^k) = residual k / (modulus k:ℝ) := by
    rw [residual,modulus]; push_cast
    field_simp
    ring
  rw [id,abs_div,abs_of_pos hm,div_le_div_iff₀ hm (by norm_num),one_mul]
  exact t

#print axioms moment
end Bolza.Gauss
