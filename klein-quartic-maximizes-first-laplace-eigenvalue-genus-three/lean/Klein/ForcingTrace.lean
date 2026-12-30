import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The upper product trace in the clique argument.  The trace estimate is
largest on the diagonal once the coefficient and the two hyperbolic sines
have the indicated lower bounds.  This avoids a separate convexity argument. -/
namespace Klein.Forcing
open Real
set_option maxHeartbeats 3500000

private theorem quarter (x : ℝ) : exp x = exp (x/4)^4 := by
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

private theorem endpointFive : exp 2.02 ≤ 7.53834 := by
  have a : exp (2.02/4) ≤ 1.656986 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [quarter]
  exact (pow_le_pow_left₀ (exp_pos _).le a 4).trans (by norm_num)

private theorem endpointSix : exp 2.115 ≤ 8.28961 := by
  have a : exp (2.115/4) ≤ 1.696811 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [quarter]
  exact (pow_le_pow_left₀ (exp_pos _).le a 4).trans (by norm_num)

private theorem endpointLow : 7.12 ≤ exp 1.9632 := by
  have a : 1.63362 ≤ exp (1.9632/4) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [quarter]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a 4)

theorem floorTrace : 3.619 < cosh 1.9632 := by
  have h : exp 1.9632 ≤ 7.53834 := (exp_le_exp.mpr (by norm_num : (1.9632 : ℝ) ≤ 2.02)).trans endpointFive
  have k : 0.13 ≤ (exp 1.9632)⁻¹ := by
    rw [← one_div,le_div_iff₀ (exp_pos _)]
    linarith only [h]
  rw [cosh_eq,exp_neg]
  linarith only [endpointLow,k]

private theorem floorSinh {x : ℝ} (l : 1.9632 ≤ x) : 3 ≤ sinh x := by
  have a := endpointLow.trans (exp_le_exp.mpr l)
  have b : exp (-x) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
  rw [sinh_eq]; linarith

private theorem upperFive : sinh 2.02 ≤ 3.7029 := by
  have h : 0.1326 ≤ (exp 2.02)⁻¹ := by
    rw [← one_div,le_div_iff₀ (exp_pos _)]
    linarith only [endpointFive]
  rw [sinh_eq,exp_neg]
  linarith only [h,endpointFive]

private theorem upperSix : sinh 2.115 ≤ 4.085 := by
  have h : 0.12 ≤ (exp 2.115)⁻¹ := by
    rw [← one_div,le_div_iff₀ (exp_pos _)]
    linarith only [endpointSix]
  rw [sinh_eq,exp_neg]
  linarith only [h,endpointSix]

/-- For half-angle sine t the corresponding cosine is 1 - 2 t². -/
noncomputable def halfTrace (u v t : ℝ) :=
  cosh u * cosh v - (1 - 2*t^2) * sinh u * sinh v

private theorem diagonal {u v t T H : ℝ} (hu : 1.9632 ≤ u) (hv : u ≤ v)
    (ht : 0 ≤ t) (hb : t ≤ T) (hT : 1/4 ≤ T) (hH : sinh v ≤ H) :
    halfTrace u v t ≤ 1 + 2*T^2*H^2 := by
  have a := floorSinh hu
  have b := floorSinh (hu.trans hv)
  have c : 0 ≤ sinh u := by linarith
  have d : 0 ≤ sinh v := by linarith
  have coeff : 1 ≤ 2*T^2*(sinh u*sinh v) := by
    have pos : 0 ≤ T := by linarith
    have e : (3:ℝ)*3 ≤ sinh u*sinh v := mul_le_mul a b (by norm_num) c
    have f := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hT 2)
      (show (0:ℝ) ≤ 2 by norm_num)) e (by norm_num) (by positivity)
    exact le_trans (by norm_num) f
  have step : cosh (v-u) * sinh u ≤ sinh v := by
    have eq := Real.sinh_add (v-u) u
    rw [sub_add_cancel] at eq
    have r := mul_nonneg (sinh_nonneg_iff.mpr (sub_nonneg.mpr hv))
      (show 0 ≤ cosh u from le_trans zero_le_one (one_le_cosh u))
    linarith only [eq,r]
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hb 2) (mul_nonneg c d)
  have f := mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr (one_le_cosh (v-u)))
  have j := mul_le_mul_of_nonneg_right step (mul_nonneg (sq_nonneg T) d)
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d hH 2) (sq_nonneg T)
  unfold halfTrace
  rw [cosh_sub] at f j
  linarith only [e,f,j,k]

theorem bound {u v t T H B : ℝ} (hu : 1.9632 ≤ u) (hv : 1.9632 ≤ v)
    (ht : 0 ≤ t) (hb : t ≤ T) (hT : 1/4 ≤ T)
    (xu : u ≤ B) (xv : v ≤ B) (h : sinh B ≤ H) :
    halfTrace u v t ≤ 1 + 2*T^2*H^2 := by
  rcases le_total u v with e|e
  · exact diagonal hu e ht hb hT ((sinh_le_sinh.mpr xv).trans h)
  · rw [show halfTrace u v t = halfTrace v u t by unfold halfTrace; ring]
    exact diagonal hv e ht hb hT ((sinh_le_sinh.mpr xu).trans h)

theorem traceFive {u v t : ℝ} (hu : 1.9632 ≤ u) (hv : 1.9632 ≤ v)
    (xu : u ≤ 2.02) (xv : v ≤ 2.02) (ht : 0 ≤ t) (hb : t ≤ 0.309021) :
    halfTrace u v t < 3.619 := by
  exact lt_of_le_of_lt (bound hu hv ht hb (by norm_num) xu xv upperFive) (by norm_num)

theorem traceSix {u v t : ℝ} (hu : 1.9632 ≤ u) (hv : 1.9632 ≤ v)
    (xu : u ≤ 2.115) (xv : v ≤ 2.115) (ht : 0 ≤ t) (hb : t ≤ 0.259) :
    halfTrace u v t < 3.25 := by
  exact lt_of_le_of_lt (bound hu hv ht hb (by norm_num) xu xv upperSix) (by norm_num)

#print axioms traceFive
#print axioms traceSix
end Klein.Forcing
