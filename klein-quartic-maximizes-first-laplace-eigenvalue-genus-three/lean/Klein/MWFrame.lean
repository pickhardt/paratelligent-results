import MWIntegrals
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! The oriented frame has first column the right normal and second column the tangent. -/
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

def rot (v p : Plane) : Plane := (v.2*p.1 + v.1*p.2, -v.1*p.1 + v.2*p.2)
def back (v p : Plane) : Plane := (v.2*p.1 - v.1*p.2, v.1*p.1 + v.2*p.2)

theorem rot_back {v : Plane} (h : Primitive.Lifted.unit v) (p : Plane) : rot v (back v p) = p := by
  unfold Primitive.Lifted.unit dot at h
  ext <;> simp only [back,rot]
  · linear_combination p.1*h
  · linear_combination p.2*h

theorem back_rot {v : Plane} (h : Primitive.Lifted.unit v) (p : Plane) : back v (rot v p) = p := by
  unfold Primitive.Lifted.unit dot at h
  ext <;> simp only [back,rot]
  · linear_combination p.1*h
  · linear_combination p.2*h

def rotate (v : Plane) (h : Primitive.Lifted.unit v) : Plane ≃L[ℝ] Plane where
  toFun := rot v
  invFun := back v
  map_add' p q := by ext <;> simp [rot] <;> ring
  map_smul' t p := by ext <;> simp [rot] <;> ring
  left_inv := back_rot h
  right_inv := rot_back h
  continuous_toFun := by unfold rot;fun_prop
  continuous_invFun := by unfold back;fun_prop

theorem dot_rot {v : Plane} (h : Primitive.Lifted.unit v) (p q : Plane) :
    dot (rot v p) (rot v q) = dot p q := by
  unfold Primitive.Lifted.unit dot at h
  simp only [dot,rot]
  linear_combination (p.1*q.1+p.2*q.2)*h

def chart (C : Family l) (i : ℕ) (s : ℝ) : Frame C.toCover where
  origin := C.path i s
  R := rotate _ (C.speed i s)
  orthogonal := dot_rot (C.speed i s)

theorem time_back {v : Plane} (h : Primitive.Lifted.unit v) (p : Plane) :
    time (back v p) = time p := by
  have k := dot_rot h (back v p) (back v p)
  rw [rot_back h] at k
  unfold dot at k
  unfold time
  congr 1
  linarith only [k]

def long (p : Plane) := Real.arsinh (p.2 / Fermi.root p.1)

theorem inverse (p : Plane) : Fermi.plane p.1 (long p) = p := by
  exact Prod.ext rfl (by
    change Fermi.root p.1 * sinh (long p) = p.2
    rw [long,sinh_arsinh,mul_div_cancel₀ _ (Fermi.pos _).ne'])

#print axioms chart

end Window
end
end Klein.Spline.Deck.Patches
