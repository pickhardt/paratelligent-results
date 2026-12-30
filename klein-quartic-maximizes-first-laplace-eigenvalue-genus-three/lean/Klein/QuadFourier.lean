import QuadHermite
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier eigenvalues of the Hermite functions

For the kernel exp(-itx), integration by parts converts the first-order
Hermite identity into a recurrence for the Fourier integrals. The Gaussian
integral fixes the normalization. Integrability of every term is proved
before applying integration by parts over the entire real line.
-/
namespace Klein.Quad
open Real MeasureTheory
open Complex (I)
noncomputable section
set_option maxHeartbeats 3000000

def psi (n : ℕ) (x : ℝ) : ℂ := ↑(hermite n x * exp (-(1/2)*x^2))

private theorem hermite_d (n : ℕ) (x : ℝ) :
    HasDerivAt (hermite n) (2*x*hermite n x - hermite (n+1) x) x ∧
    HasDerivAt (hermite (n+1)) (2*((n:ℝ)+1)*hermite n x) x := by
  induction n with
  | zero =>
    have a : hermite 0 = fun _ => 1 := funext hermite_zero
    have b : hermite 1 = fun z => 2*z := funext hermite_one
    simp only [Nat.cast_zero,zero_add,a,b,sub_self,one_mul,mul_one]
    exact ⟨hasDerivAt_const _ _, by simpa using (hasDerivAt_id' x).const_mul (2:ℝ)⟩
  | succ n ih =>
    constructor
    · rw [hermite_recurrence n]
      convert ih.2 using 1
      ring
    · have e : hermite (n+2) =
          fun t => 2*t*hermite (n+1) t - 2*((n:ℝ)+1)*hermite n t :=
        funext (hermite_recurrence n)
      rw [e]
      convert (((hasDerivAt_id' x).const_mul (2:ℝ)).mul ih.2).sub
        (ih.1.const_mul (2*((n:ℝ)+1))) using 1
      push_cast
      ring

theorem psi_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (psi n) (n * psi (n-1) x - (1/2)*psi (n+1) x) x := by
  have d := (hermite_d n x).1.mul (((hasDerivAt_id' x).pow 2).const_mul (-(1/2):ℝ)).exp
  unfold psi
  convert d.ofReal_comp using 1
  cases n with
  | zero => simp; ring
  | succ n =>
    rw [Nat.succ_sub_one,hermite_recurrence n]
    push_cast
    ring

private theorem poly_int (p : Poly) (k : ℕ) :
    Integrable (fun x : ℝ => ev p x * (x^k * exp (-(1/2)*x^2))) := by
  induction p generalizing k with
  | nil => simp [ev]
  | cons a p ih =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)
      (s:=(k:ℝ)) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity))
    simp only [Real.rpow_natCast] at h
    convert (h.const_mul (a:ℝ)).add (ih (k+1)) using 1
    funext x
    rw [ev,pow_succ,Pi.add_apply]
    ring

theorem psi_int (n : ℕ) : Integrable (psi n) := by
  have h : Integrable (fun x : ℝ => hermite n x * (x^0 * exp (-(1/2)*x^2))) := by
    unfold hermite; apply poly_int
  simp only [pow_zero,one_mul] at h
  exact h.ofReal

def phase (t x : ℝ) : ℂ := Complex.exp (-I*t*x)

private theorem phase_deriv (t x : ℝ) :
    HasDerivAt (phase t) ((-I*t)*phase t x) x := by
  unfold phase
  convert ((hasDerivAt_id' x).ofReal_comp.const_mul (-I*t)).cexp using 1
  simp [mul_comm]

theorem phase_psi_int (n : ℕ) (t : ℝ) : Integrable (fun x => phase t x * psi n x) := by
  have hc : Continuous (phase t) := continuous_iff_continuousAt.mpr
    fun x => (phase_deriv t x).continuousAt
  refine (psi_int n).bdd_mul hc.aestronglyMeasurable ⟨1, fun x => ?_⟩
  simp [phase,Complex.norm_exp]

private def F (n : ℕ) (t : ℝ) := ∫ x : ℝ, phase t x * psi n x

private theorem step (n : ℕ) (t : ℝ) :
    F (n+1) t = 2*n*F (n-1) t - 2*I*t*F n t := by
  have e₁ : (fun x => phase t x * (n * psi (n-1) x - (1/2)*psi (n+1) x)) =
      fun x => n * (phase t x * psi (n-1) x) - (1/2) * (phase t x * psi (n+1) x) := by
    funext x; ring
  have e₂ : (fun x => (-I*t*phase t x) * psi n x) =
      fun x => -I*t * (phase t x * psi n x) := by
    funext x; ring
  have il := (phase_psi_int (n-1) t).const_mul (n:ℂ)
  have ir := (phase_psi_int (n+1) t).const_mul (1/2:ℂ)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u':=fun x => (-I*t)*phase t x)
    (v':=fun x => n * psi (n-1) x - (1/2)*psi (n+1) x)
    (phase_deriv t) (psi_deriv n)
    (by simp only [Pi.mul_def]; rw [e₁]; exact il.sub ir)
    (by simp only [Pi.mul_def]; rw [e₂]; exact (phase_psi_int n t).const_mul _)
    (phase_psi_int n t)
  rw [e₁,e₂,integral_sub il ir,integral_const_mul,integral_const_mul,integral_const_mul] at h
  unfold F
  linear_combination -2 * h

private theorem base (t : ℝ) : F 0 t = (√(2*π):ℂ) * psi 0 t := by
  have h := fourierIntegral_gaussian (b:=(1/2:ℂ)) (by norm_num) (-(t:ℂ))
  have c : ((π:ℂ) / (1/2)) ^ (1/2:ℂ) = (√(2*π):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    ring
  rw [c] at h
  unfold F phase psi
  simp only [hermite_zero,one_mul,Complex.ofReal_exp]
  push_cast
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with x
    rw [mul_neg,neg_mul]
  · congr 2
    ring

theorem hermite_fourier (n : ℕ) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (-I*t*x) * psi n x) =
      (-I)^n * (√(2*π):ℂ) * psi n t := by
  change F n t = _
  induction n using Nat.twoStepInduction with
  | zero => simpa using base t
  | one =>
    rw [step 0,base]
    simp [psi]
    ring
  | more n ih ih' =>
    rw [step (n+1),Nat.succ_sub_one,ih,ih']
    unfold psi
    rw [hermite_recurrence n,pow_succ (-I) (n+1),pow_succ (-I) n]
    push_cast
    linear_combination 2*((n:ℂ)+1)*(-I)^n*(√(2*π):ℂ)*
      (hermite n t:ℂ)*Complex.exp (-(1/2)*(t:ℂ)^2) * Complex.I_sq

#print axioms hermite_fourier
end
end Klein.Quad
