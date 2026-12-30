import AFrames
import MWPeriod

/-! # The hyperboloid area form in arbitrary orthogonal frames

For tangent vectors u and v at z, the determinant of their spatial
parts equals the oriented Lorentz volume of (z,u,v) times z's time
coordinate. This identity keeps track of the area factor when a change
of frame moves the center of a chart.
-/
namespace Klein.Pants.Weave.Paving.Riemann
open Primitive Primitive.Lifted Darts.Project Real Spline.Deck.Patches Spline.Axis
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem area_form {z u v : Space} (hz : upper z) (hu : lor z u = 0) (hv : lor z v = 0) :
    z.1 * det3 z u v = det u.2 v.2 := by
  have e := hz.1
  simp only [lor,Lifted.dot,det3,det] at e hu hv ⊢
  linear_combination (u.2.1*v.2.2-u.2.2*v.2.1) * e -
    (z.2.1*v.2.2-z.2.2*v.2.1)*hu + (z.2.1*u.2.2-z.2.2*u.2.1)*hv

theorem gram (u v : V) :
    (det u v)^2 = Lifted.dot u u * Lifted.dot v v - (Lifted.dot u v)^2 := by
  simp only [det,Lifted.dot]
  ring

def dx := ContinuousLinearMap.fst ℝ ℝ ℝ
def dy := ContinuousLinearMap.snd ℝ ℝ ℝ
def speed (p : V) : V →L[ℝ] ℝ :=
  (1/(2*time p)) • ((p.1 • dx + p.1 • dx) + (p.2 • dy + p.2 • dy))

theorem time_deriv (p : V) : HasFDerivAt time (speed p) p := by
  have x : HasFDerivAt Prod.fst dx p := hasFDerivAt_fst
  have y : HasFDerivAt Prod.snd dy p := hasFDerivAt_snd
  unfold speed time
  simp only [sq]
  apply (((x.mul x).const_add (1:ℝ)).add (y.mul y)).sqrt
  exact (show 0 < 1 + p.1*p.1 + p.2*p.2 by
    linarith only [mul_self_nonneg p.1,mul_self_nonneg p.2]).ne'

theorem speed_dot (p v : V) : time p * speed p v = Lifted.dot p v := by
  have h : 0 < time p := by unfold time; positivity
  simp [speed,dx,dy,Lifted.dot]
  field_simp
  ring

variable {l : ℕ → ℝ} {U : Lifted.Cover l} (w : Spline.Deck.Patches.Frame U)

def tangent (p : V) : V →L[ℝ] Space := (speed p).prod w.R.toContinuousLinearMap

theorem lift_deriv (p : V) : HasFDerivAt w.lift (tangent w p) p :=
  (time_deriv p).prodMk w.R.hasFDerivAt

theorem normal (p v : V) : lor (w.lift p) (tangent w p v) = 0 := by
  change time p * speed p v - Lifted.dot (w.R p) (w.R v) = 0
  rw [w.orthogonal,speed_dot,sub_self]

theorem orthogonal : |det (w.R (1,0)) (w.R (0,1))| = 1 := by
  have e := gram (w.R (1,0)) (w.R (0,1))
  rw [w.orthogonal,w.orthogonal,w.orthogonal] at e
  have h := (sq_eq_sq_iff_abs_eq_abs _ (1:ℝ)).mp
    (e.trans (by norm_num [Lifted.dot]))
  rwa [abs_one] at h

theorem normalization (p : V) :
    time p * |det3 (w.lift p) (tangent w p (1,0)) (tangent w p (0,1))| = 1 := by
  have h := congrArg abs (area_form (w.sheet p) (normal w p (1,0)) (normal w p (0,1)))
  rw [abs_mul,abs_of_pos (w.sheet p).2] at h
  exact h.trans (orthogonal w)

#print axioms normalization
end
end Klein.Pants.Weave.Paving.Riemann
