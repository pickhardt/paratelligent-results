import BoxChart
import FixTrans

/-! The regular heptagon fixes the origin of the chart. Isolating the
positive cubic root first avoids numerical trigonometry. -/
namespace Klein.Box
open Real Klein.Fix
noncomputable section
set_option maxHeartbeats 2200000

structure Reference (L : ℝ) (c : Point) : Prop where
  nonnegative : 0 ≤ L
  polygon : cosh (L/8) = 1/2 + cos (2*π/7)
  coordinates : ∀ i, c i = if i.val < 6 then L/2 else L/8

private theorem heptagon :
    1.246979603 ≤ 2*cos (2*π/7) ∧ 2*cos (2*π/7) ≤ 1.246979604 := by
  let t := 2*π/7
  have pt : 0 < t := by dsimp [t]; positivity
  have b : t < π/2 := by unfold t; linarith only [pi_pos]
  have lo := cos_lt_cos_of_nonneg_of_le_pi pt.le (show π/2 ≤ π by linarith only [pi_pos]) b
  rw [cos_pi_div_two] at lo
  have hi := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (show t ≤ π by linarith only [b,pi_pos]) pt
  rw [cos_zero] at hi
  have f : cos (2*(2*t)) = cos (3*t) := by
    rw [show 2*(2*t) = 2*π-3*t by unfold t; ring, cos_two_pi_sub]
  rw [cos_two_mul,cos_two_mul,cos_three_mul] at f
  let z := 2*cos t
  have eq : (z-2)*(z^3+z^2-2*z-1) = 0 := by
    unfold z
    linarith only [f]
  have g := (mul_eq_zero.mp eq).resolve_left (by unfold z; linarith only [hi])
  have zp : 0 ≤ z := by unfold z; linarith only [lo]
  have o : 1 ≤ z := by
    by_contra! p
    nlinarith only [g, mul_le_mul_of_nonneg_right p.le zp,
      mul_le_mul_of_nonneg_right p.le (sq_nonneg z)]
  change 1.246979603 ≤ z ∧ z ≤ 1.246979604
  constructor
  · by_contra! p
    have q : 0 ≤ z^2 + 1.246979603*z + 1.246979603^2 + z + 1.246979603 - 2 := by
      nlinarith only [o,sq_nonneg z]
    linarith only [g,mul_nonneg (sub_nonneg.mpr p.le) q]
  · by_contra! p
    have q : 0 ≤ z^2 + 1.246979604*z + 1.246979604^2 + z + 1.246979604 - 2 := by
      nlinarith only [o,sq_nonneg z]
    linarith only [g,mul_nonneg (sub_nonneg.mpr p.le) q]

private theorem le_interval {a b : B} {s t : ℝ} (ha : a.Has s) (hb : b.Has t)
    (ok : (a.ok && b.ok && decide (a.h ≤ b.l)) = true) : s ≤ t := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact le_of_mul_le_mul_right
    ((ha ok.1.1).2.trans ((Int.cast_le.mpr ok.2).trans (hb ok.1.2).1)) unit_pos

private theorem edgeBounds : cosh 0.49199328 ≤ 1.1234898015 ∧
    1.123489802 ≤ cosh 0.49199329 := by
  have a := le_interval (B.rat_has 49199328 100000000).cosh
    (B.rat_has 11234898015 10000000000) (by decide +kernel)
  have b := le_interval (B.rat_has 1123489802 1000000000)
    (B.rat_has 49199329 100000000).cosh (by decide +kernel)
  constructor
  · convert a using 2 <;> norm_num
  · convert b using 2 <;> norm_num

variable {L : ℝ} {c : Point}

theorem Reference.bounds (r : Reference L c) : 0.49199328 ≤ L/8 ∧ L/8 ≤ 0.49199329 := by
  have a : cosh 0.49199328 ≤ cosh (L/8) := by
    linarith only [r.polygon, heptagon.1, edgeBounds.1]
  have b : cosh (L/8) ≤ cosh 0.49199329 := by
    linarith only [r.polygon, heptagon.2, edgeBounds.2]
  simpa only [abs_of_nonneg (div_nonneg r.nonnegative (by norm_num : (0:ℝ) ≤ 8)),
    abs_of_pos (by norm_num : (0:ℝ)<0.49199328),abs_of_pos (by norm_num : (0:ℝ)<0.49199329)]
    using And.intro (cosh_le_cosh.mp a) (cosh_le_cosh.mp b)

theorem Reference.rounding (r : Reference L c) (i : Fin 12) : |binary i - c i| ≤ 0.00000004 := by
  rw [r.coordinates, binary, abs_le]
  split <;> constructor <;> linarith only [r.bounds.1,r.bounds.2]

#print axioms Reference.rounding
end
end Klein.Box
