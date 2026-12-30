import AHol
import APlane
import ATangent

/-! # Developed points and tangent frames
The input concerns single geodesics, in arbitrary centered frames.
Only the endpoint position is prescribed by the geodesic equation. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

attribute [local instance] Sheets.grp
open Project

structure Development (d : Sheets a) where
  pos : a.Point → d.G → a.Point → Space
  vec : a.Point → d.G → a.Point → V → Space
  above : ∀ x g y, upper (pos x g y)
  project : ∀ x g y, a.proj x (pos x g y) = y
  origin : ∀ x, pos x 1 x = base
  frame : ∀ x v, vec x 1 x v = (0,v)
  normal : ∀ x g y v, lor (pos x g y) (vec x g y v) = 0
  norm : ∀ x g y v, unit v → lor (vec x g y v) (vec x g y v) = -1
  volume : ∀ x g y u v, det3 (pos x g y) (vec x g y u) (vec x g y v) = det u v
  travel : ∀ x g i s t,
    pos x (g * ((d.f i s)⁻¹ * d.f i t)) (a.path i t) =
    flow (pos x g (a.path i s)) (vec x g (a.path i s) (a.tangent i s)) (t-s)

namespace Development
variable {d : Sheets a} (D : Development d)

def rot (x : a.Point) (g : d.G) (y : a.Point) (v : V) :=
  vel (D.pos x g y) (D.vec x g y v)

theorem centered (x : a.Point) (v : V) : D.rot x 1 x v = v := by
  simp [rot,D.origin,D.frame,vel,base]

theorem same (x : a.Point) (g : d.G) (n : ℕ) (s t : ℝ) :
    D.rot x g (a.path n s) (a.tangent n s) =
    D.rot x (g * ((d.f n s)⁻¹ * d.f n t)) (a.path n t) (a.tangent n t) := by
  by_cases e : t = s
  · simp [e]
  have h := D.travel x (g * ((d.f n s)⁻¹ * d.f n t)) n t s
  rw [mul_assoc, mul_assoc (d.f n s)⁻¹, mul_inv_cancel_left, inv_mul_cancel, mul_one,← neg_sub] at h
  exact Project.direction (sub_ne_zero.mpr e) (D.travel x g n s t) h

theorem segment (x : a.Point) (g : d.G) (m : Marks a i j k) (b : Arc) :
    let n := Marks.carrier (i:=i) (j:=j) (k:=k) b.1
    let r := (m.interval b.1).r
    let s := (m.interval b.1).s
    D.rot x g (a.path n r) (a.tangent n r) =
        D.rot x (g*d.step m b) (a.path n s) (a.tangent n s) ∧
    ∃ t : ℝ, xy (D.pos x (g*d.step m b) (a.path n s)) =
      xy (D.pos x g (a.path n r)) + t • D.rot x g (a.path n r) (a.tangent n r) := by
  intro n r s
  have h := D.same x g n r (m.stop b)
  have c := Project.chord (D.above _ _ _) (D.above _ _ _) (D.travel x g n r (m.stop b))
  rw [m.stop_read b (a.path n) (a.primitive n),m.stop_read b (a.tangent n) (periodic_tangent a n)] at h
  rw [m.stop_read b (a.path n) (a.primitive n)] at c
  exact ⟨h,c⟩

#print axioms segment
end Development
end
end Klein.Primitive.Lifted.Darts
