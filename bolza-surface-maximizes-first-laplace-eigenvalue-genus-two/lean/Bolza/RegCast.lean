import RegCompare
import NineteenCodeChart
import NineteenTilesBase

/-! # Real interpretation of the finite test

The three symbolic inputs are the two Cartesian coordinates and the
squared radius from the same run of the trial program. -/
namespace Bolza.Cert
open Radial
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000

theorem realize (v : ℕ → ℝ) (i : ℕ) (l : ℤ) (r : Option ℕ) (p : Block) (z : Triangle.Plane)
    (e : (v 8721, v 8722) = z) (a : v 8725 = Triangle.radiusSq z)
    (b : v i = val (v 8721) (v 8722) (v 8725) (chan l r p)) :
    v i = Radial.channel (expansion l) r p (Triangle.cpx z) := by
  subst z
  rw [b,← val_chan,Triangle.radius,a]
  rfl

theorem component {i : ℕ} {l : ℤ} {r : Option ℕ} {p : Block}
    (h : testAt i l r p = true) (x y : ℝ) :
    Cub.Trace.reg x y i = Radial.channel (expansion l) r p
      (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y))) := by
  exact realize (Cub.Trace.reg x y) i l r p (Triangle.chart Triangle.P Triangle.Q (x,y))
    (Cub.Trace.coordinates x y) (Cub.Trace.radius x y)
    (read x y i (q:=chan l r p) (lookup (i:=i) (l:=l) (r:=r) (p:=p) h))

#print axioms component
end Bolza.Cert
