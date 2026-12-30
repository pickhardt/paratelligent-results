import JBPolynomial
/-! # Covariant derivatives on the reference disk -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open Column
def factor (z : ℂ) : ℝ := (1-‖z‖^2)/2
def logD (z : ℂ) (i : Bool) : ℝ := (if i then z.im else z.re) / factor z
def symbol (z : ℂ) (i j k : Bool) : ℝ :=
  (if i=k then logD z j else 0) + (if j=k then logD z i else 0) -
    (if i=j then logD z k else 0)
def tensor (z : ℂ) (i j : Bool) : Vec :=
  partialDD z i j - (symbol z i j false:ℂ) • partialD z false -
    (symbol z i j true:ℂ) • partialD z true
def gradient (z : ℂ) : ℝ := factor z ^ 2 * (‖partialD z false‖^2 + ‖partialD z true‖^2)
def hessian (z : ℂ) : ℝ := factor z ^ 4 *
  ((‖tensor z false false‖^2 + ‖tensor z false true‖^2) +
    (‖tensor z true false‖^2 + ‖tensor z true true‖^2))
variable {z : ℂ} (h : ‖z‖ ≤ 0.301)
include h
theorem factor_bound : 0.4 ≤ factor z ∧ factor z ≤ 1/2 := by
  unfold factor
  constructor <;> linarith only [sq_nonneg ‖z‖,pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem log_bound (k : Bool) : |logD z k| ≤ 1 := by
  have p := (factor_bound h).1
  have q : |if k then z.im else z.re| ≤ ‖z‖ := by
    split
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  rw [logD,abs_div,abs_of_pos (by linarith : 0 < factor z),div_le_iff₀ (by linarith)]
  linarith

theorem symbol_bound (i j k : Bool) : |symbol z i j k| ≤ 1 := by
  cases i <;> cases j <;> cases k <;> simp [symbol,show ∀ l, |logD z l| ≤ 1 from log_bound h]

theorem tensor_bound (i j : Bool) : ‖tensor z i j‖ ≤ normBudget 2 + 2*normBudget 1 := by
  have f (k : Bool) : ‖(symbol z i j k:ℂ) • partialD z k‖ ≤ normBudget 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (symbol_bound h i j k)).trans (first_bound h k)
  unfold tensor
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (f true)).trans ?_)
  linarith only [f false,second_bound h i j]

theorem gradient_bound : 2*gradient z ≤ normBudget 1 ^ 2 := by
  have a := pow_le_pow_left₀ (norm_nonneg _) (first_bound h false) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (first_bound h true) 2
  have u := pow_le_pow_left₀ (by linarith only [(factor_bound h).1] : 0 ≤ factor z)
    (factor_bound h).2 2
  have e := mul_le_mul u (add_le_add a b) (by positivity) (by positivity)
  unfold gradient
  linarith only [e]

theorem hessian_bound : 2*hessian z ≤ (normBudget 2+2*normBudget 1)^2 := by
  let t := normBudget 2+2*normBudget 1
  have q (i j : Bool) : ‖tensor z i j‖^2 ≤ t^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (tensor_bound h i j) 2
  have u := pow_le_pow_left₀ (by linarith only [(factor_bound h).1] : 0 ≤ factor z)
    (factor_bound h).2 4
  have e := mul_le_mul u (add_le_add (add_le_add (q false false) (q false true))
    (add_le_add (q true false) (q true true))) (by positivity) (by positivity)
  unfold hessian
  change _ ≤ t^2
  refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hx : 0 ≤ t^2 := sq_nonneg _
  generalize t^2 = X at hx ⊢
  linarith only [hx]

#print axioms hessian_bound
end Tiles
end
end Klein.Stability
