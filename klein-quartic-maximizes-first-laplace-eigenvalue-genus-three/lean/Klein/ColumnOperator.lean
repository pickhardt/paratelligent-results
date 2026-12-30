import KAnalyticQuadrature
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Amplification of an arbitrary mirror error by either signed class test. -/
namespace Klein.Column
open Finset
noncomputable section
set_option maxHeartbeats 2300000

theorem frob_zero_le (A : CMat) : 0 ≤ frob A := Real.sqrt_nonneg _

theorem frob_triangle (A B : CMat) :
    frob (fun i j => A i j + B i j) ≤ frob A + frob B := by
  have nonneg := add_nonneg (frob_zero_le A) (frob_zero_le B)
  have c : (∑ i ∈ range 8, ∑ j ∈ range 8, ‖A i j‖ * ‖B i j‖) ≤ frob A * frob B := by
    have u := sum_mul_sq_le_sq_mul_sq (range 8 ×ˢ range 8)
      (fun k => ‖A k.1 k.2‖) (fun k => ‖B k.1 k.2‖)
    simp only [sum_product] at u
    apply le_of_sq_le_sq _ (mul_nonneg (frob_zero_le A) (frob_zero_le B))
    rw [mul_pow,frob_sq,frob_sq]
    exact u
  apply le_of_sq_le_sq _ nonneg
  rw [frob_sq]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2).trans
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith only [c,frob_sq A,frob_sq B]

theorem frob_scale (z : ℂ) (A : CMat) :
    frob (fun i j => z * A i j) ≤ ‖z‖ * frob A := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (frob_zero_le A))
  rw [frob_sq,mul_pow,frob_sq]
  simp only [norm_mul,mul_pow,mul_sum,le_refl]

private theorem gain (b : Bool) : ‖classFactor b‖ ≤ 1 / 9 := by
  have h : (9:ℝ)/7 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold classFactor
  split <;> simp only [norm_div,norm_mul,norm_neg,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_ofNat] <;>
    apply one_div_le_one_div_of_le (by norm_num) <;> linarith

def projected (b : Bool) (E : ℕ → CMat) : CMat := fun i j =>
  E 0 i j + classFactor b * ∑ k ∈ range 42, E (k+1) i j

theorem frob_projected (b : Bool) (E : ℕ → CMat) {e : ℝ}
    (h : ∀ k < 43, frob (E k) ≤ e) : frob (projected b E) ≤ 6*e := by
  have hn := (frob_zero_le _).trans (h 0 (by decide))
  have s (n : ℕ) (a : n ≤ 42) :
      frob (fun i j => ∑ k ∈ range n, E (k+1) i j) ≤ (n:ℝ) * e := by
    induction n with
    | zero => simp [frob]
    | succ n ih =>
      simp only [sum_range_succ]
      apply (frob_triangle (fun i j => ∑ k ∈ range n, E (k+1) i j) (E (n+1))).trans
      push_cast
      linarith only [ih (by omega),h (n+1) (by omega)]
  let z : CMat := fun i j => ∑ k ∈ range 42, E (k+1) i j
  apply (frob_triangle (E 0) (fun i j => classFactor b * z i j)).trans
  have hz : frob z ≤ 42*e := by simpa using s 42 (by decide)
  have u := (frob_scale (classFactor b) z).trans (mul_le_mul (gain b) hz (frob_zero_le z) (by norm_num))
  linarith only [h 0 (by decide),u,hn]

/-- The unperturbed test retains twice the appropriate class component.
Each unitary transport has the same error norm as the original. -/
structure ClassPerturbation (A : CMat) (b : Bool) (m e : ℝ) where
  retained : CMat
  defects : ℕ → CMat
  target : frob retained ≤ 2*m
  isometry : ∀ k < 43, frob (defects k) ≤ e
  formula : A = fun i j => retained i j + projected b defects i j

theorem ClassPerturbation.bound {A : CMat} {b : Bool} {m e : ℝ}
    (p : ClassPerturbation A b m e) : frob A ≤ 2*m + 6*e := by
  rw [p.formula]
  exact (frob_triangle p.retained _).trans (add_le_add p.target (frob_projected b p.defects p.isometry))

#print axioms ClassPerturbation.bound
end
end Klein.Column
