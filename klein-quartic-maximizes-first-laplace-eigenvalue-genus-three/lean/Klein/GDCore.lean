import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Stretch of a systolic core in Beltrami coordinates

Write X+iY for the Beltrami coefficient in the unit tangent frame and
u for the logarithmic conformal correction. The same nonnegative
remainder has an individual bound from the supremum of u and a second
bound retaining its integral. Only Y² occurs in the quadratic term. -/
namespace Klein.Core
open MeasureTheory Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

def speed (X Y u : ℝ) := exp u * sqrt ((1+X)^2 + Y^2)

theorem speed_le {X Y u k b : ℝ} (hk : k < 1) (h : |X| ≤ k) (hu : 0 ≤ u)
    (hb : exp u ≤ b) :
    speed X Y u ≤ 1 + X + ((1+k)*(exp u-1) + b/(2*(1-k))*Y^2) := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have d : 0 < 2*(1-k) := by linarith
  let z := Y^2/(2*(1-k))
  have z0 : 0 ≤ z := div_nonneg (sq_nonneg _) d.le
  have cross : Y^2 ≤ 2*(1+X)*z := by
    calc
      _ = 2*(1-k)*z := (mul_div_cancel₀ _ d.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) z0
  have a : sqrt ((1+X)^2 + Y^2) ≤ 1+X+z := by
    apply (sqrt_le_left (by linarith)).mpr
    linarith only [cross,sq_nonneg z]
  refine (mul_le_mul_of_nonneg_left a (exp_pos u).le).trans ?_
  have e : b/(2*(1-k))*Y^2 = b*z := by
    dsimp [z]
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right hb z0,
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (one_le_exp_iff.mpr hu))]

theorem conformal_le {u b : ℝ} (hu : 0 ≤ u) (hb : exp u ≤ b) :
    exp u-1 ≤ b*u := by
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-u)) (exp_pos u).le
  rw [← exp_add,add_neg_cancel,exp_zero] at a
  linarith only [a,mul_le_mul_of_nonneg_right hb hu]

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {X Y u : S → ℝ} {k b L : ℝ}

structure Data (μ : Measure S) (X Y u : S → ℝ) (k b : ℝ) : Prop where
  bounded : ∀ᵐ s ∂μ, |X s| ≤ k ∧ 0 ≤ u s ∧ exp (u s) ≤ b
  realInt : Integrable X μ
  realSq : Integrable (fun s => (X s)^2) μ
  imagSq : Integrable (fun s => (Y s)^2) μ
  logInt : Integrable u μ
  correction : Integrable (fun s => exp (u s)-1) μ
  speedInt : Integrable (fun s => speed (X s) (Y s) (u s)) μ

def remainder (μ : Measure S) (Y u : S → ℝ) (k b : ℝ) :=
  (1+k)*(∫ s, exp (u s)-1 ∂μ) + b/(2*(1-k))*(∫ s, (Y s)^2 ∂μ)

namespace Data
variable (a : Data μ X Y u k b)
include a

theorem nonneg (hk : 0 ≤ k) (hu : k < 1) (hb : 1 ≤ b) : 0 ≤ remainder μ Y u k b := by
  apply add_nonneg
  · apply mul_nonneg (by linarith)
    apply integral_nonneg_of_ae
    exact a.bounded.mono (fun _ h => sub_nonneg.mpr (one_le_exp_iff.mpr h.2.1))
  · exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      (integral_nonneg fun _ => sq_nonneg _)

theorem trial (hk : k < 1) (int : Integrable (fun _ : S => (1:ℝ)) μ)
    (mass : (∫ _ : S, (1:ℝ) ∂μ) = L) :
    (∫ s, speed (X s) (Y s) (u s) ∂μ) ≤ L + (∫ s, X s ∂μ) + remainder μ Y u k b := by
  have c := a.correction.const_mul (1+k)
  have d := a.imagSq.const_mul (b/(2*(1-k)))
  have j := integral_mono_ae a.speedInt ((int.add'' a.realInt).add'' (c.add'' d))
    (a.bounded.mono (fun _ h => speed_le hk h.1 h.2.1 h.2.2))
  rw [integral_add (int.add'' a.realInt) (c.add'' d),integral_add int a.realInt,
    integral_add c d,mass,integral_const_mul,integral_const_mul] at j
  exact j

theorem individual (hk : 0 ≤ k) (int : Integrable (fun _ : S => (1:ℝ)) μ)
    (mass : (∫ _ : S, (1:ℝ) ∂μ) = L) :
    remainder μ Y u k b ≤ L*(1+k)*(b-1) + b/(2*(1-k))*(∫ s, (Y s)^2 ∂μ) := by
  have h := integral_mono_ae a.correction (int.const_mul (b-1)) (a.bounded.mono
    (fun _ h => by simp only [mul_one]; exact sub_le_sub_right h.2.2 1))
  rw [integral_const_mul,mass] at h
  exact add_le_add ((mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1+k)).trans_eq
    (by ring)) le_rfl

theorem averaged (hk : 0 ≤ k) :
    remainder μ Y u k b ≤ b*(1+k)*(∫ s, u s ∂μ) + b/(2*(1-k))*(∫ s, (Y s)^2 ∂μ) := by
  have h := integral_mono_ae a.correction (a.logInt.const_mul b)
    (a.bounded.mono (fun _ h => conformal_le h.2.1 h.2.2))
  rw [integral_const_mul] at h
  exact add_le_add ((mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1+k)).trans_eq
    (by ring)) le_rfl

theorem cauchy (int : Integrable (fun _ : S => (1:ℝ)) μ)
    (mass : (∫ _ : S, (1:ℝ) ∂μ) = L) (pos : 0 < L) :
    (∫ s, X s ∂μ)^2 ≤ L*(∫ s, (X s)^2 ∂μ) := by
  let A := ∫ s, X s ∂μ
  have c := a.realInt.const_mul (2*A)
  have d := int.const_mul (A^2/L)
  have h := integral_mono (c.sub' d) (a.realSq.const_mul L) (fun s => by
    change 2*A*X s - A^2/L*1 ≤ L*(X s)^2
    rw [mul_one,sub_le_comm,le_div_iff₀ pos]
    linarith only [sq_nonneg (A-L*X s)])
  rw [integral_sub c d,integral_const_mul,integral_const_mul,mass,integral_const_mul,
    div_mul_cancel₀ _ pos.ne'] at h
  dsimp only [A] at h
  linarith only [h]

end Data
end
end Klein.Core
