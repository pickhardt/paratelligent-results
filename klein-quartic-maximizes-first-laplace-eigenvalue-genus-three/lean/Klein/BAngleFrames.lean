import BAngleSigns
/-! Normalization of Lorentz data for a periodic boundary. -/
namespace Klein.Primitive.Lifted.Darts.Strip
open Real Project Half
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

open Pants.Weave.Paving
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

def infinity : Space := (1,0,1)

theorem support_eq (p u : Space) : det3 p u infinity = K p u := by
  simp only [det3,det,infinity,K,B]
  ring

/-- In the frame at the initial vertex of a side, its outgoing
tangent is the second vector of the preceding crossing. -/
def heading (m : Marks a i j k) (side : Bool) {n : ℕ} [NeZero n]
    (label : Fin n → Arc) (v : Fin n) := leave m side (label ((finRotate n).symm v))

/-- Lifted crossing frames. Carry the initial point and tangent to the
next crossing, applying the axial translation at the seam. Each oriented
supporting line has the attracting endpoint of the core on its left. -/
structure Lifts (m : Marks a i j k) (side : Bool) (w : List Arc) (n : ℕ) [NeZero n] (L : ℝ) where
  label : Fin n → Arc
  uses : (List.ofFn label).Perm w
  frame : Fin n → Motion
  support : ∀ v, 0 < det3 ((frame v).L Lifted.base)
    ((frame v).L (0,heading m side label v)) infinity
  endpoint : ∀ v, flow ((frame v).L Lifted.base)
    ((frame v).L (0,heading m side label v)) (m.width (label v)) =
    translate (seam v * L) ((frame (finRotate n v)).L Lifted.base)
  terminal : ∀ v, velocity ((frame v).L Lifted.base)
    ((frame v).L (0,heading m side label v)) (m.width (label v)) =
    translate (seam v * L) ((frame (finRotate n v)).L (0,enter m side (label v)))

namespace Lifts
variable {m : Marks a i j k} {side : Bool} {w : List Arc} {n : ℕ} [NeZero n] {L : ℝ}
    (z : Lifts m side w n L)

theorem direction (v : Fin n) :
    Moving ((z.frame v).L Lifted.base) ((z.frame v).L (0,heading m side z.label v)) := by
  refine ⟨((z.frame v).time _).mpr baseOk,?_,?_,?_⟩
  · rw [(z.frame v).inner]
    simp [lor,dot,Lifted.base]
  · rw [(z.frame v).inner]
    simp [lor,heading,show ∀ t, dot (leave m side t) (leave m side t) = 1 from leftward _ _]
  · rw [← support_eq]
    exact z.support v

def polygon : Polygon m side w n L where
  label := z.label
  uses := z.uses
  p v := (z.frame v).L Lifted.base
  u v := (z.frame v).L (0,heading m side z.label v)
  directed := z.direction
  next := z.endpoint
  turnAngle v := by
    rw [z.terminal,normal,(z.frame _).inner,realized]
    simp [heading,lor]
  convex v := by
    rw [z.endpoint,z.terminal,translated_det,(z.frame _).volume]
    simpa [heading,det3,Lifted.base] using handed m side (z.label v)

#print axioms polygon
end Lifts

end
end Klein.Primitive.Lifted.Darts.Strip

