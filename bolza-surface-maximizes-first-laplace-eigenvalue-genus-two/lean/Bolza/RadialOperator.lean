import RadialRecurrence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The radial differential operator and its two uncancelled powers.
Writing the operator as m F' + (s F')' avoids divisions by s at the origin. -/

noncomputable section
namespace Bolza.Radial

set_option maxHeartbeats 1500000
variable (l : ℤ) (m : ℕ) (a : ℤ)

def expansion : ℕ → ℝ → ℝ
  | 0,_ => coeff l m a 0
  | n+1,s => expansion n s + coeff l m a (n+1) * s^(n+1)

def slope : ℕ → ℝ → ℝ
  | 0,_ => 0
  | n+1,s => slope n s + coeff l m a (n+1)*((n+1:ℕ):ℝ)*s^n

def lap : ℕ → ℝ → ℝ
  | 0,_ => 0
  | n+1,s => lap n s + (k m (n+1):ℝ)*coeff l m a (n+1)*s^n

theorem deriv_expansion (n : ℕ) (s : ℝ) :
    HasDerivAt (expansion l m a n) (slope l m a n s) s := by
  induction n with
  | zero => exact hasDerivAt_const s (coeff l m a 0)
  | succ n ih =>
    have h : expansion l m a (n+1) = fun t => expansion l m a n t + coeff l m a (n+1)*t^(n+1) := by
      funext t; rw [expansion]
    rw [h,slope,mul_assoc]
    exact ih.add ((hasDerivAt_pow (n+1) s).const_mul _)

theorem deriv_slope (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => t * slope l m a n t) (lap l m a n s - m*slope l m a n s) s := by
  induction n with
  | zero =>
    simp only [slope,lap,mul_zero,sub_zero]
    exact hasDerivAt_const s 0
  | succ n ih =>
    have h : (fun t => t*slope l m a (n+1) t) = fun t => t*slope l m a n t +
        (coeff l m a (n+1)*((n+1:ℕ):ℝ))*t^(n+1) := by
      funext t; rw [slope,pow_succ]; ring
    rw [h]
    convert ih.add ((hasDerivAt_pow (n+1) s).const_mul (coeff l m a (n+1)*((n+1:ℕ):ℝ))) using 1
    simp only [lap,slope,k,Nat.succ_sub_one]
    push_cast
    ring

def residual (n : ℕ) (s : ℝ) : ℝ :=
  -(1-s)^2 * lap l m a n s - eigen l * expansion l m a n s

theorem residual_eq (n : ℕ) (s : ℝ) :
    residual l m a n s = (k m (n+1):ℝ)*coeff l m a (n+1)*s^n -
      (k m n:ℝ)*coeff l m a n*s^(n+1) := by
  induction n with
  | zero =>
    rw [residual,lap,expansion,recurrence]
    simp [k]
  | succ n ih =>
    unfold residual at ih ⊢
    have h := recurrence l m a (n+1)
    rw [Nat.succ_sub_one] at h
    rw [lap,expansion,h]
    simp only [pow_succ] at ih ⊢
    linarith only [ih]

theorem residual_bound (ok : check l m a = true) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.23) :
    |residual l m a 24 s| ≤ 1/10^12 := by
  obtain ⟨_,hm,h25,h24⟩ := checks l m a ok
  have hm' : (m:ℝ) ≤ 40 := by exact_mod_cast hm
  have u : |(k m 24:ℝ)| ≤ 1600 := by
    unfold k; push_cast; rw [abs_of_nonneg (by positivity)]; linarith
  have v : |(k m 25:ℝ)| ≤ 1625 := by
    unfold k; push_cast; rw [abs_of_nonneg (by positivity)]; linarith
  rw [residual_eq]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg hs]
  calc
    _ ≤ 1625 * (1/2) * (0.23:ℝ)^24 + 1600*(1/2)*(0.23:ℝ)^25 := by gcongr
    _ ≤ 1/10^12 := by norm_num

end Bolza.Radial
end
