import APlane
import MWPeriod

/-! # An oriented boost fixes the right-normal coordinate

The pairings with two distinct points on the axis determine the
time and longitudinal coordinates. An oriented volume with those
same points determines the remaining signed transverse coordinate.
-/
namespace Klein.Pants.Weave.Paving.AxisShift
open Primitive Primitive.Lifted Darts.Project Real Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

theorem pairing (t : ℝ) (v : V) (z : Space) :
    lor (ray t v) z = cosh t * z.1 - sinh t * Lifted.dot v z.2 := by
  simp only [ray,lor,Lifted.dot]
  ring

theorem orientation (t : ℝ) (v : V) (z : Space) :
    det3 (ray t v) (ray (1+t) v) z = sinh 1 * det v z.2 := by
  simp only [ray,det3,det,sinh_add,cosh_add]
  linear_combination sinh 1 * (v.1 * z.2.2 - v.2 * z.2.1) * cosh_sq_sub_sinh_sq t

theorem longitudinal {v : V} (hv : Lifted.unit v) (p : V) :
    Lifted.dot v (rot v p) = p.2 := by
  unfold Lifted.unit Lifted.dot at hv
  simp only [Lifted.dot,rot]
  linear_combination p.2 * hv

theorem transverse {v : V} (hv : Lifted.unit v) (p : V) :
    det v (rot v p) = -p.1 := by
  unfold Lifted.unit Lifted.dot at hv
  simp only [det,rot]
  linear_combination -p.1 * hv

theorem spatial {u v : V} (hu : Lifted.unit u) (hv : Lifted.unit v)
    {s τ : ℝ} {p : V} {z : Space}
    (inner : ∀ t : ℝ, lor (ray t u) z = lor (ray (t-s) v) (τ,rot v p))
    (volume : det3 (ray 0 u) (ray 1 u) z =
        det3 (ray (-s) v) (ray (1+ -s) v) (τ,rot v p)) :
    z.2 = rot u (p.1,sinh s * τ + cosh s * p.2) := by
  have d : det u z.2 = -p.1 := by
    rw [show ray 1 u = ray (1+0) u by rw [add_zero],orientation,orientation,
      transverse hv] at volume
    exact mul_left_cancel₀ (sinh_pos_iff.mpr (show (0:ℝ) < 1 by norm_num)).ne' volume
  have k : Lifted.dot u z.2 = sinh s * τ + cosh s * p.2 := by
    have f := inner 0
    have g := inner 1
    simp only [pairing,longitudinal hv,zero_sub,cosh_zero,sinh_zero,cosh_neg,sinh_neg,
      cosh_sub,sinh_sub] at f g
    apply mul_left_cancel₀ (sinh_pos_iff.mpr (show (0:ℝ) < 1 by norm_num)).ne'
    linear_combination cosh 1 * f - g
  have e : back u z.2 = (p.1,sinh s * τ + cosh s * p.2) := by
    refine Prod.ext ?_ k
    simp only [back]
    unfold det at d
    linear_combination -d
  exact (rot_back hu _).symm.trans (congrArg (rot u) e)

theorem upper_ext {p q : Space} (a : upper p) (b : upper q) (v : p.2 = q.2) :
    p = q := by
  obtain ⟨hp,pp⟩ := a
  obtain ⟨hq,pq⟩ := b
  unfold lor at hp hq
  rw [v] at hp
  refine Prod.ext ?_ v
  apply mul_left_cancel₀ (add_pos pp pq).ne'
  linear_combination hp - hq

#print axioms spatial
end
end Klein.Pants.Weave.Paving.AxisShift
