import Fix
import Mathlib.Data.Real.Sqrt
/-! Checked integer square roots. The executable definitions below use
only Std. Clipping at zero agrees with Real.sqrt on negative arguments. -/

namespace Klein.Fix.B

private theorem floorSqrt_le (z : ℤ) {r : ℕ} (h : r*r ≤ z.toNat) :
    (r : ℝ) ≤ Real.sqrt z := by
  rcases le_total 0 z with hz | hz
  · apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast (show (r : ℤ) * r ≤ z from by
      calc
        _ ≤ (z.toNat : ℤ) := by exact_mod_cast h
        _ = z := Int.toNat_of_nonneg hz)
  · rw [Int.toNat_of_nonpos hz] at h
    have hr : r = 0 := by simpa using Nat.eq_zero_of_le_zero h
    rw [hr, Nat.cast_zero]
    exact Real.sqrt_nonneg _

private theorem sqrt_le_ceil (z : ℤ) {r : ℕ} (h : z.toNat ≤ r*r) :
    Real.sqrt z ≤ (r : ℝ) := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [sq]
  exact_mod_cast (show z ≤ (r : ℤ) * r from
    (Int.self_le_toNat z).trans (by exact_mod_cast h))

theorem Has.sqrt {a : B} {x : ℝ} (h : a.Has x) : a.sqrt.Has (Real.sqrt x) := by
  intro ok
  simp only [B.sqrt, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨v, lower⟩, upper⟩ := ok
  obtain ⟨hl, hu⟩ := h v
  have e : Real.sqrt x * unit = Real.sqrt (x * unit * unit) := by
    rw [mul_assoc, Real.sqrt_mul' _ (mul_self_nonneg _), Real.sqrt_mul_self unit_pos.le]
  rw [e]
  simp only [B.sqrt, Int.cast_natCast]
  refine ⟨(floorSqrt_le _ lower).trans (Real.sqrt_le_sqrt ?_),
    (Real.sqrt_le_sqrt ?_).trans (sqrt_le_ceil _ upper)⟩
  · rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right hl unit_pos.le
  · rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right hu unit_pos.le
end Klein.Fix.B
