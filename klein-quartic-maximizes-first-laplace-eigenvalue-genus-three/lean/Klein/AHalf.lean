import ARound

/-! # Developing an essential boundary in a dilation chart
Each slot is a semicircle in the upper half-plane. There is one seam,
after the final side. Adjacent tangents determine the exterior angle.
All total lengths, shifts and turns are consequences. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Strip
open Half

def seam {n : ℕ} [NeZero n] (s : Fin n) : ℤ := if s = 0 then 1 else 0

theorem strict {θ r s : ℝ} (h : θ ≤ π) (ht : cos θ = dot (tangent r) (tangent s)) : θ < π := by
  refine lt_of_le_of_ne h fun e => ?_
  subst θ
  have k := dot_eq r s
  rw [← ht,cos_pi] at k
  have j := one_le_cosh (r+s)
  rw [cosh_add] at j
  linarith

variable {n : ℕ} [NeZero n] {m : Marks a i j k} {side : Bool} {w : List Arc} {L : ℝ}

structure Sides (m : Marks a i j k) (side : Bool) (w : List Arc) (n : ℕ) [NeZero n] (L : ℝ) where
  label : Fin n → Arc
  uses : (List.ofFn label).Perm w
  r : Fin n → ℝ
  start : Fin n → ℝ
  positive : ∀ v, 0 < r v
  glue : ∀ v, height (r v) (start v + m.width (label v)) =
    exp (seam v * L) * height (r (finRotate n v)) (start (finRotate n v))
  bend : ∀ v, cos (m.rotation side (label v)) =
    dot (tangent (start v + m.width (label v))) (tangent (start (finRotate n v)))
  left : ∀ v, start (finRotate n v) ≤ start v + m.width (label v)

namespace Sides
variable (s : Sides m side w n L)

def vertex (x : Fin n) : Vertex :=
  let v := (finRotate n).symm x
  let t := s.start v + m.width (s.label v)
  { incoming := t
    outgoing := s.start x
    angle := m.rotation side (s.label v)
    lower := ((m.crossing _).bounds _ _).1
    upper := strict ((m.crossing _).bounds _ _).2 (s.bend v)
    turn := by simpa only [t,v,Equiv.apply_symm_apply] using s.bend v
    orientation := by
      have h : s.start x ≤ t := by simpa only [t,v,Equiv.apply_symm_apply] using s.left v
      apply nonneg_of_mul_nonneg_left _ (mul_pos (cosh_pos t) (cosh_pos (s.start x)))
      rw [det_eq,sub_nonneg,sinh_le_sinh]
      exact h }

theorem sum (f : Arc → ℝ) : (w.map f).sum = ∑ v, f (s.label v) := by
  rw [← (s.uses.map f).sum_eq,List.map_ofFn,List.sum_ofFn]
  rfl

def chain (s : Sides m side w n L) : Chain n (w.map m.width).sum L (m.rotations side w) where
  v := s.vertex
  next := finRotate n
  radius := s.r
  pos := s.positive
  y v := height (s.r v) (s.start v)
  above v := div_pos (s.positive v) (cosh_pos _)
  seam := seam
  laps := by simp [seam]
  initial _ := rfl
  final v := by simpa only [vertex,Equiv.symm_apply_apply] using s.glue v
  perimeter := by simp only [s.sum m.width,vertex,Equiv.symm_apply_apply,add_sub_cancel_left]
  turning := by
    rw [Marks.rotations,s.sum]
    exact (Equiv.sum_comp (finRotate n).symm (fun v => m.rotation side (s.label v))).symm

#print axioms chain
end Sides
end Strip
end
end Klein.Primitive.Lifted.Darts
