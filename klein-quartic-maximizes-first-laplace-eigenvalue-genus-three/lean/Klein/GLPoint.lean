import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Two pointwise inequalities for the deformed Rayleigh quotient

Use an orthonormal oriented coframe. Multiplication by the Beltrami
coefficient after conjugation is the symmetric traceless distortion.
Centering works for every shift, including the unknown new mean. -/
namespace Klein.Stability
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

def shear (m v : ℂ) := m * conj v

def linear (m v : ℂ) := -2 * ⟪v, shear m v⟫_ℝ

def energy (m v : ℂ) := ‖v - shear m v‖^2 / (1 - ‖m‖^2)

theorem norm_shear (m v : ℂ) : ‖shear m v‖ = ‖m‖ * ‖v‖ := by
  rw [shear,norm_mul,Complex.norm_conj]

theorem centered (m : ℂ) (f c k : ℝ) (h : ‖m‖ ≤ k) (u : k < 1) :
    f^2 - 1/(1-k^2) * (‖m‖^2 * f^2) - 2*c*f ≤ (1-‖m‖^2)*(f-c)^2 := by
  have kp := (norm_nonneg m).trans h
  have a : 0 < 1-k^2 := by nlinarith
  have b : 0 < 1-‖m‖^2 := by linarith only [a,pow_le_pow_left₀ (norm_nonneg m) h 2]
  have le : 1/(1-k^2) * (‖m‖^2 * f^2) ≥ 1/(1-‖m‖^2) * (‖m‖^2 * f^2) :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le a
      (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg m) h 2) 1))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine le_trans (sub_le_sub (sub_le_sub_left le _) le_rfl) ?_
  · field_simp
    rw [div_le_iff₀ b]
    nlinarith only [sq_nonneg ((1-‖m‖^2)*c + ‖m‖^2*f)]

theorem energy_upper (m v : ℂ) (k : ℝ) (h : ‖m‖ ≤ k) (u : k < 1) :
    energy m v ≤ ‖v‖^2 + linear m v + 2/(1-k) * (‖m‖^2 * ‖v‖^2) := by
  have s := h.trans_lt u
  have a : 0 < 1-‖m‖^2 := by nlinarith [norm_nonneg m]
  have b : 0 < 1-‖m‖ := by linarith
  have L := (abs_le.mp (abs_real_inner_le_norm v (shear m v))).1
  rw [norm_shear] at L
  refine le_trans (b:= ‖v‖^2 + linear m v + 2/(1-‖m‖) * (‖m‖^2 * ‖v‖^2)) ?_ ?_
  · rw [energy,norm_sub_sq_real,norm_shear,linear,div_le_iff₀ a]
    have W : (2/(1-‖m‖) * (‖m‖^2 * ‖v‖^2)) * (1-‖m‖^2) =
        2 * (‖m‖^2 * ‖v‖^2) * (1+‖m‖) := by
      rw [show 1-‖m‖^2 = (1-‖m‖)*(1+‖m‖) by ring]
      field_simp
      ring
    rw [add_mul,W]
    linarith only [mul_le_mul_of_nonneg_left L (sq_nonneg ‖m‖)]
  · have d : 2/(1-‖m‖) ≤ 2/(1-k) :=
      div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (sub_pos.mpr u) (sub_le_sub_left h 1)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right d (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem young {E : Type*} [SeminormedAddCommGroup E] (f y : E) :
    ‖y‖^2 ≤ 1.001 * ‖f‖^2 + 1001 * ‖f-y‖^2 := by
  have b : ‖y‖ ≤ ‖f‖ + ‖f-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le f (f-y)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg y) b 2,sq_nonneg (‖f‖-1000*‖f-y‖)]

end
end Klein.Stability
