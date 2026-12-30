import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Beltrami tensor on a complex tangent plane

Its first-order term is anti-linear in the gradient. Separating this
term keeps the even part of the perturbation quadratic in the radius. -/
namespace Bolza.Green.Tensor
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

def S (b a : ℂ) :=
  (1 - ‖b‖^2 : ℝ)⁻¹ • ((2 * ‖b‖^2 : ℝ) • a - 2*b*star a)

def s (t : ℝ) := 2*0.535 + 2*0.287*t/(1-0.535*t)
def plus (t z : ℝ) := 2*0.535*z + 2*0.287/(1-0.535*t)

theorem S_formula (b a : ℂ) :
    S b a = (2*(‖b‖:ℂ)^2*a-2*b*star a)/(1-(‖b‖:ℂ)^2) := by
  simp only [S,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_inv,
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
  rw [div_eq_mul_inv,mul_comm]

theorem S_reflect (b a r : ℂ) (unit : ‖r‖ = 1) :
    r * star (S (r^2 * star b) a) = S b (r * star a) := by
  have e : r * star r = 1 := by
    rw [show star r = r⁻¹ from (Complex.inv_eq_conj unit).symm,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))]
  rw [S_formula,S_formula,norm_mul,norm_pow,unit,one_pow,one_mul,norm_star]
  simp only [Complex.star_def,map_div₀,map_sub,map_mul,map_pow,Complex.conj_conj,
    map_one,map_ofNat,Complex.conj_ofReal]
  rw [← mul_div_assoc]
  congr 1
  rw [Complex.star_def] at e
  linear_combination -2*b*a*(starRingEnd ℂ r) * e

theorem S_half_sub (b a a' : ℂ) :
    S b ((a-a')/2) = (S b a - S b a')/2 := by
  simp only [S_formula,Complex.star_def,map_div₀,map_sub,map_ofNat]
  ring

private theorem leading_norm (b a : ℂ) : ‖2*b*star a‖ = 2*‖b‖*‖a‖ := by
  simp only [norm_mul,norm_star,show ‖(2:ℂ)‖ = 2 by norm_num]

variable {b c : ℂ} {t z : ℝ}
    (ht : 0 < t) (hT : t ≤ 0.04) (hb : ‖b‖ ≤ 0.535*t)

include ht hT in
theorem s_nonneg : 0 ≤ s t := by
  have h : 0 < 1-0.535*t := by linarith
  unfold s
  positivity

include hT hb in
theorem coercive (a : ℂ) :
    (1-0.535*0.04)/(1+0.535*0.04)*‖a‖^2 ≤ ⟪a+S b a,a⟫_ℝ := by
  have lim : ‖b‖ ≤ 0.535*0.04 := by linarith
  have d : 0 < 1 - ‖b‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) lim 2]
  have main : (1 - ‖b‖^2) * ⟪a + S b a,a⟫_ℝ =
      (1 + ‖b‖^2)*‖a‖^2 - ⟪2*b*star a,a⟫_ℝ := by
    rw [S,inner_add_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,mul_add,mul_inv_cancel_left₀ d.ne']
    ring
  have lead := real_inner_le_norm (2*b*star a) a
  rw [leading_norm] at lead
  have comp : (1-0.535*0.04)/(1+0.535*0.04) ≤ (1-‖b‖)/(1+‖b‖) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [lim]
  refine (mul_le_mul_of_nonneg_right comp (sq_nonneg ‖a‖)).trans ?_
  apply le_of_mul_le_mul_left _ d
  rw [main,show (1 - ‖b‖^2) = (1-‖b‖)*(1+‖b‖) by ring,
    mul_assoc,← mul_assoc (1 + ‖b‖),mul_div_cancel₀ _ (by positivity : 1+‖b‖ ≠ 0)]
  linarith only [lead]

include ht hT hb in
theorem second_order (a : ℂ) :
    ‖S b a + 2*b*star a‖ ≤ (2*0.287*t^2/(1-0.535*t))*‖a‖ := by
  have hd : 0 < 1-0.535*t := by linarith
  have lo : 0 < 1 - ‖b‖ := by linarith
  have h : 0 < 1 - ‖b‖^2 := by
    rw [show (1-‖b‖^2) = (1-‖b‖)*(1+‖b‖) by ring]
    positivity
  have eq : S b a + 2*b*star a =
      ((1-‖b‖^2)⁻¹ * ‖b‖^2 : ℝ) • ((2:ℝ) • a - 2*b*star a) := by
    apply (smul_right_inj h.ne').mp
    rw [S,smul_add,smul_inv_smul₀ h.ne',← mul_smul,mul_inv_cancel_left₀ h.ne',
      sub_smul,one_smul,smul_sub,← mul_smul,mul_comm _ (2:ℝ)]
    abel
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity :
    0 ≤ (1-‖b‖^2)⁻¹ * ‖b‖^2)).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two,leading_norm]
  have bound : ‖b‖^2 ≤ 0.287*t^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg t]
  calc
    _ = 2*‖b‖^2/(1-‖b‖)*‖a‖ := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
      (by linarith only [bound] : 2*‖b‖^2 ≤ 2*0.287*t^2) hd
      (by linarith only [hb])) (norm_nonneg _)

include ht hT hb in
theorem total (a : ℂ) : ‖S b a‖ ≤ s t*t*‖a‖ := by
  have u := norm_sub_le (S b a + 2*b*star a) (2*b*star a)
  rw [add_sub_cancel_right,leading_norm] at u
  unfold s
  have second := second_order ht hT hb a
  simp only [div_eq_mul_inv] at second ⊢
  linarith only [u,second,mul_le_mul_of_nonneg_right hb (norm_nonneg a)]


variable (hc : ‖c‖ ≤ 0.535*t) (pair : ‖b+c‖ ≤ 2*0.535*z*t^2)

include ht hT hb hc pair in
theorem common (a : ℂ) :
    ‖(S b a + S c a)/2‖ ≤ plus t z*t^2*‖a‖ := by
  have u := second_order ht hT hb a
  have v := second_order ht hT hc a
  have f := norm_add_le (S b a + 2*b*star a) (S c a + 2*c*star a)
  have g := norm_sub_le ((S b a + 2*b*star a) + (S c a + 2*c*star a)) (2*(b+c)*star a)
  rw [show (S b a + 2*b*star a) + (S c a + 2*c*star a) - 2*(b+c)*star a =
      S b a + S c a by ring, leading_norm] at g
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  unfold plus
  simp only [div_eq_mul_inv] at u v ⊢
  linarith only [u,v,f,g,mul_le_mul_of_nonneg_right pair (norm_nonneg a)]

include ht hT hb hc pair in
theorem even (a a' : ℂ) :
    ‖(S b a + S c a')/2‖ ≤ plus t z*t^2*‖a‖ + s t*t*‖(a-a')/2‖ := by
  have id : (S b a + S c a')/2 = (S b a + S c a)/2 - S c ((a-a')/2) := by
    rw [S_half_sub]
    ring
  rw [id]
  exact (norm_sub_le _ _).trans (add_le_add (common ht hT hb hc pair a) (total ht hT hc _))

#print axioms S_reflect
#print axioms coercive
#print axioms total
#print axioms even
end
end Bolza.Green.Tensor
