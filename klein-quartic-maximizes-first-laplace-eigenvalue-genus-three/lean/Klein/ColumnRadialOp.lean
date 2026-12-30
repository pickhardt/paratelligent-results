import ColumnRadial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The radial differential operator and its two uncancelled powers.
Writing the operator as m F' + (s F')' avoids divisions by s at the origin. -/

noncomputable section
namespace Klein.Column

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable (m : ℕ)

def expansion : ℕ → ℝ → ℝ
  | 0,_ => coeff m 0
  | n+1,s => expansion n s + coeff m (n+1) * s^(n+1)

def slope : ℕ → ℝ → ℝ
  | 0,_ => 0
  | n+1,s => slope n s + coeff m (n+1)*((n+1:ℕ):ℝ)*s^n

def lap : ℕ → ℝ → ℝ
  | 0,_ => 0
  | n+1,s => lap n s + (k m (n+1):ℝ)*coeff m (n+1)*s^n

theorem deriv_expansion (n : ℕ) (s : ℝ) :
    HasDerivAt (expansion m n) (slope m n s) s := by
  induction n with
  | zero => exact hasDerivAt_const s (coeff m 0)
  | succ n ih =>
    have h : expansion m (n+1) = fun t => expansion m n t + coeff m (n+1)*t^(n+1) := by
      funext t; rw [expansion]
    rw [h,slope,mul_assoc]
    exact ih.add ((hasDerivAt_pow (n+1) s).const_mul _)

theorem deriv_slope (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => t * slope m n t) (lap m n s - m*slope m n s) s := by
  induction n with
  | zero =>
    simp only [slope,lap,mul_zero,sub_zero]
    exact hasDerivAt_const s 0
  | succ n ih =>
    have h : (fun t => t*slope m (n+1) t) = fun t => t*slope m n t +
        (coeff m (n+1)*((n+1:ℕ):ℝ))*t^(n+1) := by
      funext t; rw [slope,pow_succ]; ring
    rw [h]
    convert ih.add ((hasDerivAt_pow (n+1) s).const_mul (coeff m (n+1)*((n+1:ℕ):ℝ))) using 1
    simp only [lap,slope,k,Nat.succ_sub_one]
    push_cast
    ring

def residual (n : ℕ) (s : ℝ) : ℝ :=
  -(1-s)^2 * lap m n s - ell * expansion m n s

theorem residual_eq (n : ℕ) (s : ℝ) :
    residual m n s = (k m (n+1):ℝ)*coeff m (n+1)*s^n -
      (k m n:ℝ)*coeff m n*s^(n+1) := by
  induction n with
  | zero =>
    rw [residual,lap,expansion,recurrence]
    simp [k]
  | succ n ih =>
    unfold residual at ih ⊢
    have h := recurrence m (n+1)
    rw [Nat.succ_sub_one] at h
    rw [lap,expansion,h]
    simp only [pow_succ] at ih ⊢
    linarith only [ih]


theorem residual_bound {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.301^2) (hm : m ≤ 68)
    (hb : ∀ j ≤ 51, |coeff m j| ≤ 100) :
    |residual m 50 s| ≤ 1/10^45 := by
  have hm' : (m:ℝ) ≤ 68 := by exact_mod_cast hm
  have u : |(k m 50:ℝ)| ≤ 6000 := by
    unfold k; push_cast; rw [abs_of_nonneg (by positivity)]; linarith
  have v : |(k m 51:ℝ)| ≤ 6100 := by
    unfold k; push_cast; rw [abs_of_nonneg (by positivity)]; linarith
  rw [residual_eq]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg hs]
  have h₁ := hb 50 (by decide)
  have h₂ := hb 51 (by decide)
  calc
    _ ≤ 6100 * 100 * ((0.301:ℝ)^2)^50 + 6000*100*((0.301:ℝ)^2)^51 := by gcongr
    _ ≤ 1/10^45 := by norm_num

open Finset

def residualBound (r : ℝ) := ∑ i ∈ range 79,
  6 * magnitude i * r^(freq i) * |residual (freq i) 50 (r^2)|

theorem radial_error {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 0.301) :
    residualBound r ≤ 1 / 10^40 := by
  have e : r^2 ≤ 0.301^2 := pow_le_pow_left₀ hr hu _
  have a (i : ℕ) (hi : i ∈ range 79) : 6 * magnitude i * r^(freq i) *
      |residual (freq i) 50 (r^2)| ≤ 6 * 20 * 1 * (1/10^45) := by
    obtain ⟨hw,hw',hm,hb⟩ := bounds i (mem_range.mp hi)
    have w := hw.trans hw'
    have z : r^(freq i) ≤ 1 := pow_le_one₀ hr (by linarith)
    have q := residual_bound _ (sq_nonneg r) e hm hb
    have n : 0 ≤ magnitude i := Real.sqrt_nonneg _
    gcongr
  apply (sum_le_sum a).trans
  norm_num
#print axioms radial_error
end Klein.Column
end
