import HTAlgebra
import HTShape
namespace Klein.Spline
open Real Set Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem line_pos {i j : ℕ} (hi : i ∈ range 15) (hj : j ∈ range 15)
    (flip : Bool) {c : ℝ} (hc : 0.735 ≤ c) (hu : c ≤ 0.85) :
    0 ≤ (line i j flip).atCos c := by
  let l := line i j flip
  have q : l.good = true := (checked hi).1 j hj flip
  simp only [Line.good,decide_eq_true_eq] at q
  have a : (0:ℝ) ≤ l.a := by exact_mod_cast q.1
  have b : -4*(l.a:ℝ) ≤ l.b := by exact_mod_cast q.2.1
  have d : (l.b:ℝ) ≤ 4*l.a := by exact_mod_cast q.2.2
  apply div_nonneg _ (by norm_num : (0:ℝ) ≤ 10000)
  change 0 ≤ (l.a:ℝ)+l.b*(c-0.79)
  rcases le_total 0 (c-0.79) with z|z
  · linarith only [a, mul_le_mul_of_nonneg_right b z,
      mul_le_mul_of_nonneg_left hu a]
  · linarith only [a, mul_le_mul_of_nonneg_right d (neg_nonneg.mpr z),
      mul_le_mul_of_nonneg_left hc a]

theorem tangent {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) : 3*r-r^3*u ≤ 2/√u := by
  have h := Real.sqrt_pos.mpr hu
  rw [le_div_iff₀ h]
  have v := mul_nonneg (sq_nonneg (r*√u-1)) (show 0 ≤ r*√u+2 by positivity)
  linarith only [v,congrArg (fun t : ℝ => r^3*√u*t) (Real.sq_sqrt hu.le)]
#print axioms tangent
end
end Klein.Spline
