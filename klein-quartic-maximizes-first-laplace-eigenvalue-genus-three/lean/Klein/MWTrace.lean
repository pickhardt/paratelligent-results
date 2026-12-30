import MWPeriod
/-! The two intersecting axes are unoriented. Recover the absolute
cosine from the length of a product, without choosing its lift to SL₂. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}


def flip (d : ℝ) := if d < 0 then (-1:ℝ) else 1
theorem twice (d : ℝ) : flip d * flip d = 1 := by unfold flip; split <;> norm_num
theorem pos_flip (d : ℝ) : d * flip d = |d| := by
  unfold flip;split
  · rename_i h;rw [abs_of_neg h];ring
  · rename_i h;rw [abs_of_nonneg (le_of_not_gt h),mul_one]

theorem lagrange {u v : Plane} (h : Primitive.Lifted.unit u) (k : Primitive.Lifted.unit v) :
    dot u v ^ 2 + det u v ^ 2 = 1 := by
  unfold Primitive.Lifted.unit dot at *
  unfold det
  linear_combination (v.1*v.1+v.2*v.2)*h + k

def spin (d : Plane) (x : ℝ) := Axis.boost x d.1 d.2
def Word (u v : Plane) (a b c : ℝ) :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    |tr (Axis.mul (spin u b) (spin v (e*c)))| = 2*cosh a

theorem trace {u v : Plane} (h : Primitive.Lifted.unit u) (k : Primitive.Lifted.unit v)
    (w : Word u v a b c) (z : Face.supp a b c) :
    |dot u v| = angle a b c := by
  have hb : 0 < b := by linarith only [z.2.1.1]
  have hc : 0 < c := by linarith only [z.2.2.1]
  have hp := mul_pos (sinh_pos_iff.mpr hb) (sinh_pos_iff.mpr hc)
  obtain ⟨e,d,g⟩ := w
  have f : tr (Axis.mul (spin u b) (spin v (e*c))) =
      2*(cosh b*cosh c+e*dot u v*(sinh b*sinh c)) := by
    rcases d with rfl | rfl <;> simp [spin,tr,Axis.mul,Axis.boost,dot] <;> ring
  have p : -1 ≤ e*dot u v := by
    have r := abs_le.mp (dot_bound h k)
    rcases d with rfl | rfl <;> linarith only [r.1,r.2]
  have j := mul_le_mul_of_nonneg_right p hp.le
  have m := one_le_cosh (b-c)
  rw [cosh_sub] at m
  rw [f,abs_of_pos (by linarith only [j,m] :
    0 < 2*(cosh b*cosh c + e*dot u v*(sinh b*sinh c)))] at g
  have q : -(e*dot u v) = angle a b c := by
    rw [angle,eq_div_iff hp.ne']
    linarith only [g]
  have lower := (window z.2.1 z.2.2 z.1).1
  have t := congrArg (fun y : ℝ => |y|) q
  dsimp only at t
  rw [abs_neg,abs_mul,abs_of_pos (by linarith : 0 < angle a b c)] at t
  rcases d with rfl | rfl <;> simpa using t

structure Hit (C : Family l) (i j k : ℕ) where
  s : ℝ
  t : ℝ
  same : C.path i s = C.path j t
  word : Word (C.tangent i s) (C.tangent j t) (l k/2) (l i/2) (l j/2)

namespace Hit
variable {i j k : ℕ} (w : Hit C i j k)
def support (l : ℕ → ℝ) (i j k : ℕ) := Face.supp (l k/2) (l i/2) (l j/2)
def u := C.tangent i w.s
def v := C.tangent j w.t

def axes (ne : i ≠ j) (z : support l i j k) :
    Crossing (l k/2) (l i/2) (l j/2) where
  u := |dot w.u w.v|
  v := |det w.u w.v|
  unit := by rw [sq_abs,sq_abs];exact lagrange (C.speed _ _) (C.speed _ _)
  orientation := abs_pos.mpr (C.transverse _ _ ne _ _ w.same)
  word := by
    have h : |dot w.u w.v| = angle (l k/2) (l i/2) (l j/2) :=
      trace (C.speed _ _) (C.speed _ _) w.word z
    rw [angle,eq_div_iff (mul_pos (sinh_pos_iff.mpr (half_pos (C.positiveLength i)))
      (sinh_pos_iff.mpr (half_pos (C.positiveLength j)))).ne'] at h
    simp only [tr,Axis.mul,Axis.boost]
    linarith only [h]

#print axioms axes
end Hit

end Window
end
end Klein.Spline.Deck.Patches
