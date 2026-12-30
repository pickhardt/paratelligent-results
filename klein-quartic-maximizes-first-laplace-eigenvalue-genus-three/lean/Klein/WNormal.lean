import WRadial

/-! Normal component of the radial field on each labelled side.
The sign convention agrees with the directed trace in Atlas.scale. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

open Atlas Klein.Column
namespace Radial

def outward (s : Wall) (y : ℝ) := if s = 0 then dir s y else -dir s y

theorem outward_scale (s : Wall) (y : ℝ) :
    (Atlas.scale s y : ℂ) * dir s y = (factor (pt s y) : ℂ) * outward s y := by
  unfold Atlas.scale outward
  split <;> simp

private theorem tilt (y : ℝ) : outward 0 y = Complex.I * geoPhase t₀ := rfl

private theorem bottom (y : ℝ) : outward 1 y = -Complex.I := by
  change -(Complex.I * geoPhase 0) = _
  simp [geoPhase]

private theorem bend (y : ℝ) :
    outward 2 y = Slice.spiral (-(Complex.I * angle)) y := by
  change -(Complex.I * Complex.I * Slice.spiral (-(Complex.I * angle)) y) = _
  rw [Complex.I_mul_I,neg_one_mul,neg_neg]

theorem unit_normal (s : Wall) (y : ℝ) : ‖outward s y‖ = 1 := by
  fin_cases s
  · change ‖outward 0 y‖ = 1
    rw [tilt,norm_mul,norm_geoPhase,Complex.norm_I,one_mul]
  · change ‖outward 1 y‖ = 1
    rw [bottom,norm_neg,Complex.norm_I]
  · change ‖outward 2 y‖ = 1
    rw [bend,Slice.spiral,Complex.norm_exp]
    simp [Complex.mul_re,Slice.center,Complex.div_im]

private theorem circle_support (y : ℝ) :
    (pt 2 y).re + geoRad * (outward 2 y).re = ht ∧
    (pt 2 y).im + geoRad * (outward 2 y).im = 0 := by
  have q : pt 2 y + (geoRad:ℂ) * outward 2 y = ht := by
    rw [bend]
    exact sub_add_cancel _ _
  constructor
  · simpa using congrArg Complex.re q
  · simpa using congrArg Complex.im q

private theorem curved {z n : ℂ} (u : ‖n‖ = 1) (h : ‖z‖ < 1)
    (q : z.re + geoRad*n.re = ht) (r : z.im + geoRad*n.im = 0) :
    X z * n.re + Y z * n.im = (c - a*ht)/geoRad := by
  have v : n.re^2+n.im^2=1 := by rw [← norm_identity,u,one_pow]
  have w : geoRad^2=ht^2-1 := Real.sq_sqrt (by nlinarith only [height.1])
  have t : 2*geoRad * (z.re*n.re + z.im*n.im) = den z := by
    unfold den
    have j : (z.re+geoRad*n.re)^2 + (z.im+geoRad*n.im)^2 = ht^2 := by
      rw [q,r];ring
    linear_combination j - geoRad^2 * v - w
  have e := top_eq h
  unfold top at e
  rw [eq_div_iff (show geoRad ≠ 0 by linarith only [geoRadius.1])]
  unfold X Y
  linear_combination (potential z+c)/2*t + e/2 - a*q - b*r

theorem radial_normal (s : Wall) (y : ℝ) (h : |y| ≤ 1) :
    X (pt s y) * (outward s y).re + Y (pt s y) * (outward s y).im = weight s := by
  fin_cases s
  · change X (pt 0 y) * (outward 0 y).re + Y (pt 0 y) * (outward 0 y).im = a*sin t₀-b*cos t₀
    have f : pt 0 y = (edgeQ:ℂ) * geoPhase t₀ * Slice.center y := rfl
    rw [tilt,X,Y]
    generalize potential (pt 0 y) = m
    rw [f]
    simp [geoPhase,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Slice.center,
      Complex.mul_re,Complex.mul_im,Complex.div_im]
    ring
  · change X (pt 1 y) * (outward 1 y).re + Y (pt 1 y) * (outward 1 y).im = b
    have f : pt 1 y = (edgeP:ℂ) * geoPhase 0 * Slice.center y := rfl
    have im : (pt 1 y).im = 0 := by rw [f];simp [geoPhase,Slice.center,Complex.div_im]
    rw [bottom,Y,im]
    simp
  · exact curved (unit_normal 2 y) ((Atlas.radius 2 y h).trans_lt (by norm_num))
      (circle_support y).1 (circle_support y).2

theorem normal_on_sides (p : Sides) :
    let s := segments.wall p
    let y := segments.y p
    X (pt s y) * (outward s y).re + Y (pt s y) * (outward s y).im = sinh (pole.d p) := by
  dsimp only
  rw [radial_normal _ _ (segments.range_y p)]
  exact (sinh_arsinh (weight _)).symm

#print axioms unit_normal
#print axioms outward_scale
#print axioms normal_on_sides
end Radial
end
end Klein.Stability.Tiles.Triangulation.Standard
