import MomentPairAdd

/-! # The variation, weighted energy and scalar mass pairings

Each operator acts directly on the measured fields. The two energy
factors are complex components of a real tangent vector in an
orthonormal frame.
-/
namespace Bolza.Moment
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

def varForm : Form ℂ 2 where
  eval := variation
  cont := by unfold variation; fun_prop
  first := by intros; simp [variation,add_mul,mul_add]
  second := by intros; simp [variation,add_mul,mul_add]
  third := by intros; simp [variation,mul_add]
  pos := by norm_num
  bound a b c := by
    rw [variation,norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [norm_mul,mul_assoc] using Complex.abs_re_le_norm (a*b*c)

def wForm : Form ℂ 1 where
  eval a b c := a.re * (b * star c).re
  cont := by fun_prop
  first := by intros; simp [add_mul]
  second := by intros; rw [add_mul,Complex.add_re,mul_add]
  third := by intros; rw [star_add,mul_add,Complex.add_re,mul_add]
  pos := zero_le_one
  bound a b c := by
    rw [one_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (Complex.abs_re_le_norm _)
      (by simpa only [norm_mul,norm_star] using Complex.abs_re_le_norm (b * star c))
      (abs_nonneg _) (norm_nonneg _)

def mForm : Form ℝ 1 where
  eval a b c := a.re * b * c
  cont := by fun_prop
  first := by intros; simp [add_mul]
  second := by intros; simp [add_mul,mul_add]
  third := by intros; rw [mul_add]
  pos := zero_le_one
  bound a b c := by
    rw [one_mul,norm_mul,norm_mul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

def varPair : First.Pairing (Lp ℂ ⊤ μ) (Lp ℂ 2 μ) 2 := varForm.pairing μ
def wPair : First.Pairing (Lp ℂ ⊤ μ) (Lp ℂ 2 μ) 1 := wForm.pairing μ
def mPair : First.Pairing (Lp ℂ ⊤ μ) (Lp ℝ 2 μ) 1 := mForm.pairing μ

theorem varInt (a : Lp ℂ ⊤ μ) (b c : Lp ℂ 2 μ) :
    Integrable (fun x => variation (a x) (b x) (c x)) μ :=
  (varForm.estimate a b c).1

theorem wInt (a : Lp ℂ ⊤ μ) (b c : Lp ℂ 2 μ) :
    Integrable (fun x => (a x).re * (b x * star (c x)).re) μ :=
  (wForm.estimate a b c).1

theorem mInt (a : Lp ℂ ⊤ μ) (b c : Lp ℝ 2 μ) :
    Integrable (fun x => (a x).re * b x * c x) μ :=
  (mForm.estimate a b c).1

theorem varPair_apply (a : Lp ℂ ⊤ μ) (b c : Lp ℂ 2 μ) :
    (varPair μ).apply a b c = ∫ x, variation (a x) (b x) (c x) ∂μ := rfl

theorem wPair_apply (a : Lp ℂ ⊤ μ) (b c : Lp ℂ 2 μ) :
    (wPair μ).apply a b c = ∫ x, (a x).re * (b x * star (c x)).re ∂μ := rfl

theorem mPair_apply (a : Lp ℂ ⊤ μ) (b c : Lp ℝ 2 μ) :
    (mPair μ).apply a b c = ∫ x, (a x).re * b x * c x ∂μ := rfl

#print axioms varPair
#print axioms wPair
#print axioms mPair
#print axioms varInt
#print axioms wInt
#print axioms mInt
end
end Bolza.Moment
