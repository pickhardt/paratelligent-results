import CMTiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Hyperbolic lengths of the three common perpendiculars
The law of cosines determines each perpendicular. Its sine is easier
to use after multiplication by the two adjacent hyperbolic sines.
The square of the resulting number is symmetric in all three cuffs.
-/
namespace Klein.Hexagonal
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 28000

theorem cosh_inverse {x : ℝ} (h : 1 ≤ x) : cosh (invCosh x) = x := by
  have p : 0 < x + √(x^2-1) := add_pos_of_pos_of_nonneg (by linarith) (sqrt_nonneg _)
  have i : (x + √(x^2-1))⁻¹ = x - √(x^2-1) := by
    apply inv_eq_of_mul_eq_one_right
    linarith only [sq_sqrt (show 0 ≤ x^2-1 by nlinarith only [h])]
  rw [invCosh,cosh_log p,i]
  ring

theorem inverse_cosh {x : ℝ} (h : 0 ≤ x) : invCosh (cosh x) = x := by
  have e := cosh_inverse (one_le_cosh x)
  have i : 0 ≤ invCosh (cosh x) := log_nonneg (le_add_of_le_of_nonneg (one_le_cosh x) (sqrt_nonneg _))
  have k := le_antisymm (cosh_le_cosh.mp e.le) (cosh_le_cosh.mp e.ge)
  rwa [abs_of_nonneg i,abs_of_nonneg h] at k

variable {a b c : ℝ}

theorem seam_ratio (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    1 < (cosh a * cosh b + cosh c) / (sinh a * sinh b) := by
  apply (lt_div_iff₀ (mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb))).mpr
  have p := cosh_pos (a-b)
  rw [cosh_sub] at p
  linarith only [p,cosh_pos c]

theorem crossing_pos (ha : 0 < a) (hb : 0 < b) (c : ℝ) : 0 < crossing a b c :=
  log_pos (lt_add_of_lt_of_nonneg (seam_ratio ha hb c) (sqrt_nonneg _))

theorem cosh_crossing (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    cosh (crossing a b c) = (cosh a * cosh b + cosh c) / (sinh a * sinh b) :=
  cosh_inverse (seam_ratio ha hb c).le

theorem crossing_swap (a b c : ℝ) : crossing a b c = crossing b a c := by
  unfold crossing
  rw [mul_comm (cosh a),mul_comm (sinh a)]

theorem crossing_cofactor (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (sinh (crossing a b c) * sinh a * sinh b)^2 =
      cosh a ^ 2 + cosh b ^ 2 + cosh c ^ 2 + 2 * cosh a * cosh b * cosh c - 1 := by
  have h := (eq_div_iff (mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb)).ne').mp
    (cosh_crossing ha hb c)
  rw [mul_pow,mul_pow,sinh_sq,sub_mul,sub_mul]
  have e : cosh (crossing a b c) ^ 2 * sinh a ^ 2 * sinh b ^ 2 =
      (cosh a * cosh b + cosh c)^2 := by rw [← mul_pow,← mul_pow,mul_assoc,h]
  rw [e,sinh_sq,sinh_sq]
  ring

theorem crossing_sine (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    sinh (crossing a b c) * sinh b = sinh (crossing a c b) * sinh c := by
  have e : (sinh (crossing a b c) * sinh a * sinh b)^2 =
      (sinh (crossing a c b) * sinh a * sinh c)^2 := by
    rw [crossing_cofactor ha hb,crossing_cofactor ha hc]
    ring
  have u := sinh_pos_iff.mpr ha
  have v := sinh_pos_iff.mpr hb
  have w := sinh_pos_iff.mpr hc
  have d := sinh_pos_iff.mpr (crossing_pos ha hb c)
  have f := sinh_pos_iff.mpr (crossing_pos ha hc b)
  have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp e
  rw [abs_of_pos (mul_pos (mul_pos d u) v), abs_of_pos (mul_pos (mul_pos f u) w)] at h
  apply mul_left_cancel₀ u.ne'
  linear_combination h

#print axioms crossing_sine
end
end Klein.Hexagonal
