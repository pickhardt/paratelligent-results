import CKReference
import DPlane
import DReflect

/-! # Midpoint geometry of a regular {7,3} tessellation

Use a hyperboloid frame centered at one heptagon. Supporting geodesics have
unit spacelike normals at polar separation 2π/7. At a vertex their exterior
angle is π/3. This calculation determines the complete midpoint step,
including its straight continuation across an edge.
-/
namespace Klein.Hexagonal.KleinMap
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

/-- Angular separation of consecutive outward normals. -/
def pitch : ℝ := 2 * π / 7

/-- Point at radius r in direction t. -/
def radial (r t : ℝ) : UnitVector where
  time := cosh r
  x := sinh r * cos t
  y := sinh r * sin t
  positive := cosh_pos _
  norm := by
    linear_combination cosh_sq_sub_sinh_sq r - (sinh r)^2 * sin_sq_add_cos_sq t

/-- Outward normal to the line orthogonal to the radius at that point. -/
def outward (r t : ℝ) : Spacelike where
  t := sinh r
  x := cosh r * cos t
  y := cosh r * sin t
  unit := by
    linear_combination cosh_sq_sub_sinh_sq r + (cosh r)^2 * sin_sq_add_cos_sq t

def dot (p q : Spacelike) := p.x*q.x + p.y*q.y - p.t*q.t

theorem foot_on_line (r t : ℝ) : (outward r t).eval (radial r t) = 0 := by
  simp only [outward,Spacelike.eval,radial]
  linear_combination cosh r * sinh r * sin_sq_add_cos_sq t

theorem radius_length {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : dist base (radial r t) = r := by
  rw [plane_dist]
  simpa [pair,base,radial] using inverse_cosh hr

theorem radial_pair (r t s : ℝ) :
    pair (radial r t) (radial r s) = cosh r ^ 2 - sinh r ^ 2 * cos (s-t) := by
  simp only [radial,pair,cos_sub]
  ring

theorem outward_dot (r t s : ℝ) :
    dot (outward r t) (outward r s) = cosh r ^ 2 * cos (s-t) - sinh r ^ 2 := by
  simp only [outward,dot,cos_sub]
  ring

/-- For any point on the supporting line the radius-foot triangle is right. -/
theorem foot_triangle (r t : ℝ) (q : UnitVector) (h : (outward r t).eval q = 0) :
    pair base q = pair base (radial r t) * pair (radial r t) q := by
  simp only [Spacelike.eval,outward] at h
  simp only [pair,base,radial]
  linear_combination sinh r * h - q.time * cosh_sq_sub_sinh_sq r

theorem foot_minimizes {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (q : UnitVector)
    (h : (outward r t).eval q = 0) : r ≤ dist base q := by
  have k := mul_le_mul_of_nonneg_left (large (radial r t) q) (cosh_pos r).le
  rw [mul_one] at k
  have u : cosh r ≤ cosh (dist base q) := by
    rw [cosh_dist,foot_triangle r t q h]
    simpa only [pair,base,radial,mul_zero,zero_mul,one_mul,sub_zero] using k
  simpa only [abs_of_nonneg hr,abs_of_nonneg dist_nonneg] using cosh_le_cosh.mp u

/-- The exterior angle at a heptagon vertex, in the tangent metric. -/
def VertexAngle (r : ℝ) : Prop :=
  dot (outward r 0) (outward r pitch) = cos (π / 3)

/-- At a trivalent vertex, orient two incident normals away from
the face and the third to complete the difference of the first two. -/
theorem angle_from_third_normal (r : ℝ) (w : Spacelike)
    (ht : w.t = (outward r 0).t - (outward r pitch).t)
    (hx : w.x = (outward r 0).x - (outward r pitch).x)
    (hy : w.y = (outward r 0).y - (outward r pitch).y) :
    VertexAngle r := by
  have k := w.unit
  rw [hx,hy,ht] at k
  rw [VertexAngle,cos_pi_div_three,dot]
  linear_combination ((outward r 0).unit + (outward r pitch).unit - k) / 2

theorem pitch_pos : 0 < sin (π / 7) :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

theorem pitch_cos : cos pitch = 1 - 2 * sin (π / 7)^2 := by
  rw [show pitch = 2 * (π / 7) by unfold pitch; ring,cos_two_mul']
  linear_combination sin_sq_add_cos_sq (π/7)

theorem vertex_iff (r : ℝ) :
    VertexAngle r ↔ cosh r = 1 / (2 * sin (π / 7)) := by
  have t := pitch_pos
  have a := cosh_pos r
  rw [VertexAngle,outward_dot,sub_zero,cos_pi_div_three,pitch_cos]
  conv_rhs => rw [eq_div_iff (by positivity)]
  constructor
  · intro h
    apply (sq_eq_sq₀ (show 0 ≤ cosh r * (2 * sin (π / 7)) by positivity) zero_le_one).mp
    linear_combination 2 * (cosh_sq_sub_sinh_sq r - h)
  · intro h
    have k := congrArg (fun x : ℝ => x^2) h
    dsimp only at k
    linear_combination cosh_sq_sub_sinh_sq r - k/2

def apothem := invCosh (1 / (2 * sin (π / 7)))

theorem apothem_gt : 1 < 1 / (2 * sin (π / 7)) := by
  have h := sin_lt_sin_of_lt_of_le_pi_div_two (x:=π/7) (y:=π/6)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [sin_pi_div_six] at h
  have t := pitch_pos
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [h])

theorem apothem_pos : 0 < apothem := by
  apply Real.log_pos
  exact lt_add_of_lt_of_nonneg apothem_gt (Real.sqrt_nonneg _)

theorem apothem_angle : VertexAngle apothem :=
  (vertex_iff _).mpr (cosh_inverse apothem_gt.le)

theorem midpoint_cosine {r : ℝ} (h : VertexAngle r) (t : ℝ) :
    pair (radial r t) (radial r (t+pitch)) = 1/2 + cos pitch := by
  rw [VertexAngle,outward_dot,sub_zero,cos_pi_div_three] at h
  rw [radial_pair,add_sub_cancel_left]
  linear_combination (1 + cos pitch)*cosh_sq_sub_sinh_sq r - h

theorem midpoint_length {r : ℝ} (h : VertexAngle r) (t : ℝ) :
    dist (radial r t) (radial r (t+pitch)) = scale := by
  rw [plane_dist, midpoint_cosine h, pitch,← polygon, inverse_cosh scale_pos.le]

theorem midpoint_prev {r : ℝ} (h : VertexAngle r) (t : ℝ) :
    dist (radial r t) (radial r (t-pitch)) = scale := by
  rw [dist_comm]
  simpa only [sub_add_cancel] using midpoint_length h (t-pitch)

theorem skip_pair (r t : ℝ) :
    pair (radial r (t+pitch)) (radial r (t-pitch)) =
      1 + 2 * (pair (radial r t) (radial r (t+pitch)) - 1) * (1+cos pitch) := by
  rw [radial_pair,radial_pair,add_sub_cancel_left,
    show t-pitch - (t+pitch) = -(2*pitch) by ring,cos_neg,cos_two_mul]
  linear_combination -(1+2*cos pitch)*cosh_sq_sub_sinh_sq r

/-- Cosine at p of the angle from the ray towards q to the ray towards w.
The numerator is the spacelike product of their projected tangent vectors. -/
def tilt (p q w : UnitVector) : ℝ :=
  (pair p q * pair p w - pair q w) / (sinh (dist p q) * sinh (dist p w))

theorem tilt_midpoint {r : ℝ} (h : VertexAngle r) (t : ℝ) :
    tilt (radial r t) (radial r (t+pitch)) (radial r (t-pitch)) =
      -(cosh scale / (1+cosh scale)) := by
  have k : cosh scale = 1/2 + cos pitch := polygon
  have l : 0 < 1 + cosh scale := add_pos zero_lt_one (cosh_pos _)
  have j := sinh_pos_iff.mpr scale_pos
  rw [tilt,skip_pair,← cosh_dist,← cosh_dist,midpoint_length h,midpoint_prev h,
      show cos pitch = cosh scale - 1/2 by linarith only [k]]
  field_simp
  ring_nf
  rw [sinh_sq]
  ring

theorem side_eval (r t u : ℝ) :
    (outward r t).eval (radial r u) = cosh r * sinh r * (cos (u-t) - 1) := by
  simp only [outward,radial,Spacelike.eval,cos_sub]
  ring

theorem pair_mirror (p q : UnitVector) (n : Spacelike) :
    pair p (n.mirror q) = pair p q + 2*n.eval p*n.eval q := by
  simp only [UnitVector.pair, Spacelike.mirror,Spacelike.eval]
  ring

theorem opposite_pair (r t : ℝ) :
    pair (radial r (t+pitch)) ((outward r t).mirror (radial r (t-pitch))) =
    2 * pair (radial r t) (radial r (t+pitch))^2 - 1 := by
  rw [pair_mirror,skip_pair,side_eval,side_eval,add_sub_cancel_left,
    show t-pitch-t = -pitch by ring,cos_neg,radial_pair,add_sub_cancel_left]
  ring_nf
  rw [show sinh r ^ 4 = (sinh r ^ 2)^2 by ring,sinh_sq]
  ring

theorem midpoint_straight {r : ℝ} (h : VertexAngle r) (t : ℝ) :
    dist (radial r (t+pitch)) ((outward r t).mirror (radial r (t-pitch))) = 2*scale := by
  rw [plane_dist,opposite_pair,← cosh_dist,midpoint_length h,← show cosh (2 * scale) = 2 * cosh scale ^ 2 - 1 by rw [cosh_two_mul,sinh_sq];ring,
    inverse_cosh (mul_nonneg (by norm_num) scale_pos.le)]

def orient (p q w : UnitVector) : ℝ :=
  p.time * (q.x*w.y - q.y*w.x) + q.time * (w.x*p.y - w.y*p.x) +
  w.time * (p.x*q.y - p.y*q.x)

theorem det_radial (r s t : ℝ) :
    (radial r s).x * (radial r t).y - (radial r s).y * (radial r t).x =
      sinh r^2 * sin (t-s) := by
  simp only [radial,sin_sub]
  ring

theorem turn_formula (r t : ℝ) :
    orient (radial r t) (radial r (t+pitch)) (radial r (t-pitch)) =
      2 * cosh r * sinh r^2 * sin pitch * (1-cos pitch) := by
  rw [orient,det_radial,det_radial,det_radial,
    show t-pitch - (t+pitch) = -(2*pitch) by ring,
    show t-(t-pitch) = pitch by ring,add_sub_cancel_left]
  simp only [sin_neg,sin_two_mul,radial]
  ring

theorem turn_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < orient (radial r t) (radial r (t+pitch)) (radial r (t-pitch)) := by
  rw [turn_formula]
  have a := cosh_pos r
  have b := sinh_pos_iff.mpr hr
  have c : 0 < sin pitch := sin_pos_of_pos_of_lt_pi (by unfold pitch;linarith [pi_pos])
    (by unfold pitch;linarith [pi_pos])
  have d : 0 < 1 - cos pitch := by
    rw [pitch_cos]
    linarith only [sq_pos_of_pos pitch_pos]
  positivity

theorem turn_neg {r : ℝ} (hr : 0 < r) (t : ℝ) :
    orient (radial r t) (radial r (t-pitch)) (radial r (t+pitch)) < 0 := by
  have e (p q w : UnitVector) : orient p q w = -orient p w q := by unfold orient;ring
  rw [e]
  exact neg_neg_of_pos (turn_pos hr t)

/-- Opposite half-steps across an identified edge make a metric segment
with its true midpoint, for any choice of initial polar direction. -/
theorem midpoint_continuation (t : ℝ) :
    let p := radial apothem t
    let q := radial apothem (t+pitch)
    let w := (outward apothem t).mirror (radial apothem (t-pitch))
    dist p q = scale ∧ dist p w = scale ∧ dist q w = dist q p + dist p w := by
  dsimp only
  have e : dist (radial apothem t)
      ((outward apothem t).mirror (radial apothem (t-pitch))) = scale := by
    rw [plane_dist,pair_mirror,foot_on_line,mul_zero,zero_mul,add_zero,← plane_dist]
    exact midpoint_prev apothem_angle t
  refine ⟨midpoint_length apothem_angle t,e,?_⟩
  rw [midpoint_straight apothem_angle,dist_comm _ (radial apothem t),
    midpoint_length apothem_angle,e,two_mul]

/-- Total length of the eight individual steps. This says nothing
about the global endpoint distance in the quotient. -/
theorem eight_steps (u : Fin 8 → ℝ) (b : Fin 8 → Bool) :
    (∑ i, dist (radial apothem (u i))
      (radial apothem (if b i then u i+pitch else u i-pitch))) = 8*scale := by
  have h (i : Fin 8) : dist (radial apothem (u i))
      (radial apothem (if b i then u i+pitch else u i-pitch)) = scale := by
    split
    · exact midpoint_length apothem_angle _
    · exact midpoint_prev apothem_angle _
  simp [h]

#print axioms apothem_angle
#print axioms midpoint_continuation
#print axioms tilt_midpoint
#print axioms turn_pos
#print axioms eight_steps
end
end Klein.Hexagonal.KleinMap
