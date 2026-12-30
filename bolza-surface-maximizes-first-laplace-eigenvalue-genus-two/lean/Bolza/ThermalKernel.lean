import ThermalConstants

namespace Bolza.Thermal
open Set MeasureTheory Real Filter
noncomputable section
set_option maxHeartbeats 4000000

def integrand (d v : ℝ) :=
  (d+v)*exp (-0.0875 - (d+v)^2/1.4) / √(cosh (d+v) - cosh d)

/-- The hyperbolic heat kernel at t = 7/20, after translating the lower
limit of integration to the origin. -/
def kernel (d : ℝ) := pref * ∫ v in Ioi (0:ℝ), integrand d v

def major (y : ℝ) := 0.00004465 * (3.161+y) * exp (-(5.095*y))

theorem denominator {v y : ℝ} (hv : 0 < v) (hy : 0 ≤ y) :
    √10.608 * √v * exp (y/2+v/4) ≤ √(cosh (3.057+y+v) - cosh (3.057+y)) := by
  have a : 10.608 * exp (y+v/2) ≤ sinh (3.057+y+v/2) := by
    refine le_trans (mul_le_mul_of_nonneg_right sinhD (exp_pos _).le) ?_
    rw [add_assoc,sinh_add,← cosh_add_sinh, mul_add]
    have f : sinh 3.057 ≤ cosh 3.057 := by
      apply sub_nonneg.mp
      rw [cosh_sub_sinh]
      exact (exp_pos _).le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right f
      (le_trans (by positivity) (self_le_sinh_iff.mpr (by positivity))))
  have b := self_le_sinh_iff.mpr (show 0 ≤ v/2 by positivity)
  have c := mul_le_mul a b (by positivity) (le_trans (by positivity) a)
  have eq : cosh (3.057+y+v) - cosh (3.057+y) =
      2 * (sinh (3.057+y+v/2) * sinh (v/2)) := by
    calc
      _ = cosh (3.057+y+v/2+v/2) - cosh (3.057+y+v/2-v/2) := by ring_nf
      _ = _ := by rw [cosh_add,cosh_sub]; ring
  apply le_sqrt_of_sq_le
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt hv.le,← exp_nat_mul,eq,
    show ↑(2:ℕ)*(y/2+v/4) = y+v/2 by push_cast; ring]
  linarith only [c]

theorem halfTerms {v : ℝ} (hv : 0 < v) (d : ℝ) :
    d * monomial (1/2) 4.845 v + monomial (1/2+1) 4.845 v =
      (d+v) * exp (-(4.845*v)) / √v := by
  unfold monomial
  rw [rpow_sub_one hv.ne',show (1:ℝ)/2+1-1=1/2 by ring,← sqrt_eq_rpow]
  have a : 0 < √v := by positivity
  field_simp
  nlinarith only [congrArg (fun x => (d+v)*exp (-(4.845*v))*x) (sq_sqrt hv.le)]

def scale (y : ℝ) := (0.0011775 / √10.608) * exp (-(5.095*y))

theorem pointwise {v y : ℝ} (hv : 0 < v) (hy : 0 ≤ y) :
    integrand (3.057+y) v ≤ scale y *
      ((3.057+y) * monomial (1/2) 4.845 v + monomial (1/2+1) 4.845 v) := by
  unfold integrand
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (denominator hv hy)) ?_
  rw [add_assoc,halfTerms hv]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (tangent (y+v)) (by positivity)) (by positivity)) ?_
  apply le_of_eq
  unfold scale
  have e : exp (-(4.595*(y+v))) =
      exp (-(5.095*y)) * exp (-(4.845*v)) * exp (y/2+v/4) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  rw [e]
  field_simp
  ring

/-- A single tangent to the quadratic exponent yields two gamma integrals. -/
theorem kernelBound {y : ℝ} (hy : 0 ≤ y) :
    kernel (3.057+y) ≤ major y := by
  have f := finite (a:=1/2) (by norm_num) (show 0 < 4.845 by norm_num)
  have g := finite (a:=1/2+1) (by norm_num) (show 0 < 4.845 by norm_num)
  have h := ((f.const_mul (3.057+y)).add g).const_mul (scale y)
  have pp : 0 ≤ pref := by unfold pref; positivity
  unfold kernel
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ h ?_) pp) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have p : 0 < v := hv
    change 0 ≤ integrand _ _
    unfold integrand; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact pointwise hv hy
  rw [integral_const_mul,integral_add' (f.const_mul (3.057+y)) g,
    integral_const_mul,moment (by norm_num) (by norm_num),moment (by norm_num) (by norm_num),
    Gamma_add_one (by norm_num),Gamma_one_half_eq,rpow_add (by norm_num : (0:ℝ)<1/4.845),
    rpow_one, ← sqrt_eq_rpow]
  calc
    _ = (pref / √10.608 * √(1/4.845) * √π) * 0.0011775 *
        (3.057+y+1/(2*4.845)) * exp (-(5.095*y)) := by
      unfold scale
      ring
    _ ≤ major y := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply mul_le_mul _ _ (by positivity) (by norm_num)
      · linarith only [prefBound]
      · norm_num; linarith

/-- A ball may sample a radius smaller than the distance of its center. -/
theorem comparison {y d : ℝ} (hy : 0 ≤ y) (hd : 3.057+y ≤ d) :
    kernel d ≤ major y := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hd
  rw [add_assoc]
  refine le_trans (kernelBound (add_nonneg hy hz)) ?_
  have a : 3.161 + (y+z) ≤ (3.161+y) * exp (5.095*z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    nlinarith
  unfold major
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num))
    (exp_pos _).le) ?_
  rw [mul_assoc,mul_assoc,← exp_add,show 5.095*z + -(5.095*(y+z)) = -(5.095*y) by ring]
  exact le_of_eq (by ring)

#print axioms comparison
end
end Bolza.Thermal
