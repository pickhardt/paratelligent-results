import BAngleFlow
/-! Normalization of Lorentz data for a periodic boundary. -/
namespace Klein.Primitive.Lifted.Darts.Strip
open Real Project Half
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

/-- A periodic geodesic polygon in Lorentz coordinates. The seam
identification is the boost whose axis is the vertical diameter. -/
structure Polygon {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}
    (m : Marks a i j k) (side : Bool) (w : List Arc) (n : ℕ) [NeZero n] (L : ℝ) where
  label : Fin n → Arc
  uses : (List.ofFn label).Perm w
  p : Fin n → Space
  u : Fin n → Space
  directed : ∀ v, Moving (p v) (u v)
  next : ∀ v, flow (p v) (u v) (m.width (label v)) =
    translate (seam v * L) (p (finRotate n v))
  turnAngle : ∀ v, cos (m.rotation side (label v)) =
    -lor (velocity (p v) (u v) (m.width (label v))) (translate (seam v * L) (u (finRotate n v)))
  convex : ∀ v, 0 ≤ det3 (flow (p v) (u v) (m.width (label v)))
    (velocity (p v) (u v) (m.width (label v))) (translate (seam v * L) (u (finRotate n v)))

theorem height_eq {p u : Space} {s : ℝ} (g : phase p u s) :
    height (1 / K p u) s = 1 / B p := by
  simp only [height,←g.1,div_eq_mul_inv,mul_inv]
  ring

namespace Polygon
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}
    {m : Marks a i j k} {side : Bool} {w : List Arc} {n : ℕ} [NeZero n] {L : ℝ}
    (d : Polygon m side w n L)
def s (v : Fin n) := initial (d.p v) (d.u v)

theorem start (v : Fin n) : phase (d.p v) (d.u v) (d.s v) :=
  initial_pair (d.directed v)

theorem joint (v : Fin n) :
    cos (m.rotation side (d.label v)) =
      dot (tangent (d.s v + m.width (d.label v))) (tangent (d.s (finRotate n v))) ∧
    d.s (finRotate n v) ≤ d.s v + m.width (d.label v) := by
  have g := travel (d.start v) (m.width (d.label v))
  have k := d.convex v
  have j := flow_tangent (d.directed v) (m.width (d.label v))
  rw [d.next] at g k j
  have z := move (d.start (finRotate n v)) (seam v * L)
  have e := up (seam v * L) (d.directed (finRotate n v)).point
  have h := (normal (seam v * L) _ _).trans (d.directed (finRotate n v)).tangent
  exact ⟨(d.turnAngle v).trans (bend e j h g z).symm,turn e j h g z k⟩

def sides : Sides m side w n L where
  label := d.label
  uses := d.uses
  r v := 1/K (d.p v) (d.u v)
  start := d.s
  positive v := one_div_pos.mpr (d.directed v).right
  glue v := by
    have g := height_eq (travel (d.start v) (m.width (d.label v)))
    rw [K_flow,d.next,translated,exp_neg] at g
    rw [g,height_eq (d.start _)]
    simp only [one_div,mul_inv,inv_inv]
  bend v := (d.joint v).1
  left v := (d.joint v).2

#print axioms sides
end Polygon

end
end Klein.Primitive.Lifted.Darts.Strip

