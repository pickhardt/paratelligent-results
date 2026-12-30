import QuadIntegral
import Mathlib.Tactic.FieldSimp
/-!
# Rational upper bounds for Gaussian Selberg integrals

Writing the hyperbolic tangent as one minus a positive correction gives a
Gaussian moment and a single integral with a known sign. The correction
on (0,4] is bounded below by an ordinary polynomial. On (4,∞) we need
only its sign. The final comparison takes place entirely over the integers.
-/
namespace Klein.Quad
open Real Set MeasureTheory
set_option maxHeartbeats 1800000

private theorem correction (u y : ℝ) :
    exp (-u) * (1 - tanh y) = 2 / (exp (u + 2*y) + exp u) := by
  have ht : 1 - tanh y = 2 / (exp (2*y) + 1) := by
    rw [tanh_eq_sinh_div_cosh,one_sub_div (cosh_pos y).ne',cosh_sub_sinh,
      div_eq_div_iff (cosh_pos _).ne' (by positivity),cosh_eq,mul_add,
      ← exp_add,show -y + 2*y = y by ring]
    ring
  rw [ht, exp_neg, exp_add u]
  field_simp
  ring

private theorem inner_bound {p q : List ℤ} {D E x a : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hx : 0 < x)
    (hin : D * ev q x * (exp (x^2/2 + 2*(a*x)) + exp (x^2/2)) ≤ 2*E*ev p (x^2)) :
    x * ev p (x^2) * exp (-(x^2)/2) / D * tanh (a*x) + x * ev q x / E ≤
      x * ev p (x^2) * exp (-(x^2)/2) / D := by
  rw [add_comm,← le_sub_iff_add_le,← mul_one_sub,neg_div]
  calc
    _ = x * (ev q x / E) := by ring
    _ ≤ x * (ev p (x^2) / D * (2 / (exp (x^2/2 + 2*(a*x)) + exp (x^2/2)))) := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      rw [div_mul_div_comm,div_le_div_iff₀ hE (by positivity)]
      linarith only [hin]
    _ = _ := by rw [← correction]; ring

theorem tanh_bound (p q : List ℤ) (D E targetNumerator : ℤ) (d : ℕ) (a : ℝ)
    (hD : 0 < D) (hE : 0 < E) (hd : 0 < d)
    (hdiv : ∀ n ∈ List.range (q.length+2), 2 ≤ n → n ∣ d)
    (arith : (whole p * (d:ℤ) * E - sectionNum 4 d q * D) * 100000 ≤
      targetNumerator * D * d * E)
    (hin : ∀ x : ℝ, 0 < x → x ≤ 4 →
      (D:ℝ) * ev q x * (exp (x^2/2 + 2*(a*x)) + exp (x^2/2)) ≤ 2*(E:ℝ)*ev p (x^2))
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ ev p (x^2)) :
    (∫ x in Ioi (0:ℝ), x * ev p (x^2) * exp (-(x^2)/2) / D * tanh (a*x)) ≤
      (targetNumerator:ℝ) / 100000 := by
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hEr : 0 < (E:ℝ) := by exact_mod_cast hE
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  refine (bound p q 4 d D E hd hdiv (tanh_integrable p D a) ?_ ?_).trans ?_
  · intro x hx h4
    exact inner_bound hDr hEr hx (hin x hx (by norm_num at h4; exact h4))
  · intro x h4
    have hx : 0 < x := lt_trans (by norm_num) h4
    apply mul_le_of_le_one_right
    · exact div_nonneg (mul_nonneg (mul_nonneg hx.le (hp x hx)) (exp_pos _).le) hDr.le
    · rw [tanh_eq_sinh_div_cosh]
      exact (div_le_one (cosh_pos _)).mpr (sinh_lt_cosh _).le
  · have s : ((whole p:ℝ) * d * E - (sectionNum 4 d q:ℝ) * D) * 100000 ≤
        (targetNumerator:ℝ) * D * d * E := by exact_mod_cast arith
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [s]

#print axioms tanh_bound
end Klein.Quad
