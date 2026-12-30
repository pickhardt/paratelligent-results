import MWTrace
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

def reflect (a b : ℝ) (p : Plane) : Plane := (flip a*p.1,flip b*p.2)
def mirror (a b : ℝ) : Plane ≃L[ℝ] Plane where
  toFun := reflect a b
  invFun := reflect a b
  map_add' p q := by ext <;> simp [reflect] <;> ring
  map_smul' t p := by ext <;> simp [reflect] <;> ring
  left_inv p := by simp [reflect,← mul_assoc,twice]
  right_inv p := by simp [reflect,← mul_assoc,twice]
  continuous_toFun := by unfold reflect;fun_prop
  continuous_invFun := by unfold reflect;fun_prop

theorem mirror_dot (a b : ℝ) (p q : Plane) :
    dot (mirror a b p) (mirror a b q) = dot p q := by
  change dot (reflect a b p) (reflect a b q) = _
  simp only [dot,reflect]
  linear_combination (p.1*q.1)*twice a+(p.2*q.2)*twice b

namespace Hit
variable {i j k : ℕ} (w : Hit C i j k)
  (ne : i ≠ j) (z : support l i j k)

def node : Frame C.toCover where
  origin := C.path i w.s
  R := (mirror (dot w.u w.v) (det w.u w.v)).trans (rotate _ (C.speed i w.s))
  orthogonal p q := (dot_rot (C.speed i w.s) _ _).trans (mirror_dot _ _ p q)

def base (p : Plane) :=
  (w.node.R (spatial (w.axes ne z) p.1 p.2))

def normal1 (p : Plane) := back w.u (w.base ne z p)
def normal2 (p : Plane) := back w.v (w.base ne z p)

theorem first (p : Plane) :
    (w.normal1 ne z p).1 = flip (dot w.u w.v) * p.1 := by
  change (back w.u (rot w.u (reflect (dot w.u w.v) (det w.u w.v)
      (spatial (w.axes ne z) p.1 p.2)))).1 = _
  rw [back_rot (show Primitive.Lifted.unit w.u from C.speed _ _)]
  rfl

theorem second (p : Plane) : (w.normal2 ne z p).1 = p.2 := by
  let d := dot w.u w.v
  let e := det w.u w.v
  let q := spatial (w.axes ne z) p.1 p.2
  change (back w.v (rot w.u (reflect d e q))).1 = _
  calc
    _ = d*flip d*q.1 + e*flip e*q.2 := by
      simp only [back,rot,reflect,d,e,dot,det]
      ring
    _ = p.2 := by
      rw [pos_flip,pos_flip]
      exact (recover (w.axes ne z) p.1 p.2).2

theorem origin (y : Plane) (p : Plane) {d : ℕ} {s : ℝ} (e : C.path d s = C.path i w.s)
    (f : y = back (C.tangent d s) (w.base ne z p)) :
    (chart C d s).map y = w.node.map (spatial (w.axes ne z) p.1 p.2) := by
  subst y
  change C.proj (C.path d s) (time (back _ (w.base ne z p)),rot (C.tangent d s)
    (back _ (w.base ne z p))) = C.proj (C.path i w.s) (time (spatial _ p.1 p.2),w.base ne z p)
  rw [e,rot_back (C.speed _ _),time_back (C.speed _ _)]
  have r := w.node.orthogonal (spatial (w.axes ne z) p.1 p.2) (spatial (w.axes ne z) p.1 p.2)
  have q : time (w.base ne z p) = time (spatial (w.axes ne z) p.1 p.2) := by
    unfold time base
    unfold dot at r
    congr 1
    linarith only [r]
  rw [q]

#print axioms second
#print axioms origin
end Hit

end Window
end
end Klein.Spline.Deck.Patches
