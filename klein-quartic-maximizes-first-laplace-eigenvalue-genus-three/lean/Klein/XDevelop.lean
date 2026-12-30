import XAnchor
import XRealArc
import XAlong

/-! # Development of a wall along the real disk diameter

The inverse placement of the diameter gives the whole parametrized edge.
Its derivative is the oriented unit tangent, also at the two endpoints.
This applies to the repeated first wall after a full circuit. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open Atlas
open private right_inverse from XTransfer

theorem straighten_W (s : Wall) (y : ℝ) (h : y ∈ Atlas.interval) :
    (straighten s).atZ (pt s y) = W (travel s y,0) := by
  rw [real_arc s _ (straighten_start s) (straighten_real s) (straighten_pos s) y h,
    W_axis,travel,cayley]
  push_cast
  rfl

def intoWall (n : ℕ) : Motion :=
  (right_inverse ((run n).comp (straighten (pathWall n)))).choose

theorem intoWall_eq (n : ℕ) {z : ℂ} (h : ‖z‖ < 1) :
    ((run n).comp (straighten (pathWall n))).atZ ((intoWall n).atZ z) = z :=
  (right_inverse ((run n).comp (straighten (pathWall n)))).choose_spec z h

def geo (n : ℕ) (s : ℝ) : ℂ := (intoWall n).atZ (W (s,0))

theorem geo_inside (n : ℕ) (s : ℝ) : ‖geo n s‖ < 1 := (intoWall n).maps (W_inside _)

theorem geo_point (n : ℕ) (y : ℝ) (h : y ∈ Atlas.interval) :
    geo n (station n y) = pt (pathWall n) y := by
  have a : ‖pt (pathWall n) y‖ < 1 :=
    (Atlas.radius _ _ (abs_le.mpr h)).trans_lt (by norm_num)
  apply ((run n).comp (straighten (pathWall n))).injective_at (geo_inside _ _) a
  rw [geo,intoWall_eq _ (W_inside _),Motion.comp_apply _ _ a,straighten_W _ _ h,run_axis]

private theorem axis_line (s : ℝ) : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) sx s :=
  (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0:ℝ))

theorem geo_speed (n : ℕ) (y : ℝ) (h : y ∈ Atlas.interval) :
    HasDerivAt (geo n)
      ((Glass.turn (backwards n) * Glass.gauge (path n) y) • unitDir (pathWall n) false y)
      (station n y) := by
  let φ := stripMap (intoWall n)
  have d : DifferentiableAt ℝ φ (corePoint n y) :=
    (strip_smooth (intoWall n)).differentiable (by norm_num) _
  have a (t : ℝ) (ht : t ∈ Atlas.interval) : φ (corePoint n t) = pt (pathWall n) t :=
    geo_point n t ht
  rw [← core_tangent n y h d a]
  exact d.hasFDerivAt.comp_hasDerivAt (station n y) (axis_line _)

theorem W_nonzero (t : ℝ) : _root_.deriv (fun x : ℝ => W (x,0)) t ≠ 0 := by
  have d := (W_smooth.differentiable (by norm_num) (t,0)).hasFDerivAt.comp_hasDerivAt
    t (axis_line t)
  have v : _root_.deriv (fun x : ℝ => W (x,0)) t = fderiv ℝ W (t,0) sx := d.deriv
  have a : Strip.argument sx = 1 := by simp [Strip.argument_apply,sx]
  rw [v,W_deriv (by simp),a,one_mul]
  exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    (pow_ne_zero _ (Strip.E_ne _))

#print axioms straighten_W
#print axioms geo_point
#print axioms geo_speed
#print axioms W_nonzero
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
