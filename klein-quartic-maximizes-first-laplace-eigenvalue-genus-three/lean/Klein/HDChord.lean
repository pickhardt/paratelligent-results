import HDBounds

/-! # The normalization of a regular quadrilateral arc

The two coordinates of a chord are measured from the feet of the
common perpendicular. The first-variation equations have opposite
signs at the initial and terminal points. Their sum forces symmetry.
The cubic identity for the heptagon then determines the absolute
coordinate. -/
namespace Klein.Pants
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

private theorem heptagon_root :
    let z := 2*cos (2*π/7)
    z^3 + z^2 - 2*z - 1 = 0 := by
  let t := 2*π/7
  have hi := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
    (show t ≤ π by unfold t; linarith only [pi_pos])
    (show 0 < t by unfold t; linarith only [pi_pos])
  rw [cos_zero] at hi
  have f : cos (2*(2*t)) = cos (3*t) := by
    rw [show 2*(2*t) = 2*π-3*t by unfold t; ring, cos_two_pi_sub]
  rw [cos_two_mul,cos_two_mul,cos_three_mul] at f
  let z := 2*cos t
  have e : (z-2)*(z^3+z^2-2*z-1) = 0 := by unfold z; linarith only [f]
  exact (mul_eq_zero.mp e).resolve_left (by unfold z; linarith only [hi])

theorem seam_gt {d : ℝ} (pos : 0 < d) : 1 < seam d := by
  have one : 1 < cosh (4*d) := by
    rw [← cosh_zero,cosh_lt_cosh,abs_zero]
    exact abs_pos.mpr (by linarith)
  apply (lt_div_iff₀ (sub_pos.mpr one)).mpr
  linarith

theorem seam_identity {d : ℝ} (pos : 0 < d) (poly : cosh d = 1/2 + cos (2*π/7)) :
    seam d * (cosh d + 1) = 2*cosh (2*d) + 1 - cosh d := by
  have p : 1 < cosh (4*d) := by
    rw [← cosh_zero,cosh_lt_cosh,abs_zero]
    exact abs_pos.mpr (by linarith)
  unfold seam
  rw [div_mul_eq_mul_div,div_eq_iff (sub_pos.mpr p).ne']
  have twice (x : ℝ) : cosh (2*x) = 2*(cosh x)^2 - 1 := by
    rw [cosh_two_mul]
    linarith only [cosh_sq_sub_sinh_sq x]
  rw [show 4*d=2*(2*d) by ring,twice,twice,poly]
  let z := 2*cos (2*π/7)
  have eq : z^3 + z^2 - 2*z - 1 = 0 := heptagon_root
  have f := congrArg (fun x => (z+3)*(z^2+z-1)*x) eq
  dsimp only [z] at f
  linarith only [f]

structure Chord (d p : ℝ) where
  x : ℝ
  y : ℝ
  length : seam d * cosh x * cosh y - sinh x * sinh y = cosh (2*d)
  initial : seam d * sinh x * cosh y - cosh x * sinh y = p
  terminal : seam d * cosh x * sinh y - sinh x * cosh y = -p

namespace Chord
variable {d p : ℝ} (a : Chord d p)

theorem reflect (pos : 0 < d) : a.y = -a.x := by
  have h : (seam d - 1)*sinh (a.x+a.y) = 0 := by
    rw [sinh_add]
    linarith only [a.initial,a.terminal]
  have e := sinh_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_pos.mpr (seam_gt pos)).ne')
  linarith only [e]

theorem projection (pos : 0 < d) : (seam d + 1)*sinh (2*a.x) = 2*p := by
  have h := a.initial
  rw [a.reflect pos,sinh_neg,cosh_neg] at h
  rw [sinh_two_mul]
  linarith only [h]

theorem same (b : Chord d p) (pos : 0 < d) : a.x = b.x := by
  have h := mul_left_cancel₀ (by linarith only [seam_gt pos] : seam d + 1 ≠ 0)
    ((a.projection pos).trans (b.projection pos).symm)
  linarith only [sinh_inj.mp h]

theorem radius (pos : 0 < d) (poly : cosh d = 1/2 + cos (2*π/7)) :
    |2*a.x| = d := by
  have h := a.length
  rw [a.reflect pos,sinh_neg,cosh_neg] at h
  have k := cosh_sq_sub_sinh_sq a.x
  have e : (seam d + 1)*cosh (2*a.x) = (seam d + 1)*cosh d := by
    rw [cosh_two_mul]
    linarith only [h,k,congrArg (fun x => seam d*x) k,seam_identity pos poly]
  have j := mul_left_cancel₀ (by linarith only [seam_gt pos] : seam d + 1 ≠ 0) e
  exact (le_antisymm (cosh_le_cosh.mp j.le) (cosh_le_cosh.mp j.ge)).trans (abs_of_pos pos)

#print axioms radius
end Chord
end
end Klein.Pants
