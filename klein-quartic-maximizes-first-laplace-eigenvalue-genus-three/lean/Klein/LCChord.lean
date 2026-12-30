import LCFrame

/-! # Straight boundary arcs in the chart of two crossing lifts

At each endpoint the derivative matrix carries the coordinate
directions to the marked unit tangents up to scale. Its orientation
and the choice of orientation on the lifted third geodesic can both
reverse. Their signs cancel. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

def action (r s x : V) : V := (r.1*x.1+r.2*x.2,s.1*x.1+s.2*x.2)

structure Transport (u v x y : V) where
  first : V
  second : V
  m : ℝ
  n : ℝ
  along : action first second x = m • u
  axis : action first second y = n • v
  parity : 0 < det first second * m * n

theorem Transport.orient {u v x y : V} (d : Transport u v x y)
    {t : ℝ} (e : 0 < t * det u v) : 0 < t * det x y := by
  have k : det d.first d.second * det x y = d.m*d.n * det u v := by
    calc
      _ = det (action d.first d.second x) (action d.first d.second y) := by
        simp only [det,action]
        ring
      _ = _ := by
        rw [d.along,d.axis]
        simp [det]
        ring
  have z : 0 < det d.first d.second ^ 2 :=
    sq_pos_of_ne_zero (by intro h;have g := d.parity;rw [h,zero_mul,zero_mul] at g;exact lt_irrefl _ g)
  apply pos_of_mul_pos_right _ z.le
  convert mul_pos d.parity e using 1
  linear_combination t*det d.first d.second*k

variable {a : Cycles l} {i j k : ℕ}
structure Straight (a : Cycles l) (i j k : ℕ) where
  start : V
  velocity : V
  duration : ℝ
  horizontal : start.2 = 0
  vertical : start.1 + duration*velocity.1 = 0
  p : V
  q : V
  hi : p ∈ a.toFamily.hits k i
  hj : q ∈ a.toFamily.hits k j
  left : (a.chart i j).disk start.1 start.2
  right : (a.chart i j).disk 0 (start.2+duration*velocity.2)
  d1 : Transport (a.tangent k p.1) (a.tangent i p.2) velocity (1,0)
  d2 : Transport (a.tangent k q.1) (a.tangent j q.2) velocity (0,1)
  along : ∀ t, (a.chart i j).disk (start.1+t*velocity.1) (start.2+t*velocity.2) →
    ∃ s, a.path k s = (a.chart i j).project (start.1+t*velocity.1) (start.2+t*velocity.2)

def Straight.line (d : Straight a i j k) (h : a.surface.meet k i = 1)
    (g : a.surface.meet k j = 1) : Chart.Line (a.chart i j) i j k where
  x := d.start.1
  t := d.duration
  u := d.velocity.1
  v := d.velocity.2
  hit := d.vertical
  left := by simpa [d.horizontal] using d.left
  right := by simpa [d.horizontal] using d.right
  orient := by
    change 0 < (intersection (a.v k) (a.v i):ℝ)*(-d.velocity.2) ∧
      0 < (intersection (a.v k) (a.v j):ℝ)*d.velocity.1
    exact ⟨by simpa [det] using d.d1.orient (a.sign h d.hi),
      by simpa [det] using d.d2.orient (a.sign g d.hj)⟩
  lift r e := by
    have u := d.along r
    rw [d.horizontal,zero_add] at u
    exact u e

#print axioms Straight.line

end Lifted
end
end Klein.Primitive
