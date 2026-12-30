import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-! # Sparse trivariate polynomials used in the register check

No uniqueness property of normal forms is needed. Soundness uses
only that sorting and collecting like terms preserve evaluation. -/
namespace Bolza.Cert
abbrev Key := ℕ × ℕ × ℕ
abbrev Term := Key × ℚ
abbrev Poly := List Term

def X : Poly := [((1,0,0),1)]
def Y : Poly := [((0,1,0),1)]
def S : Poly := [((0,0,1),1)]
def const (c : ℚ) : Poly := if c = 0 then [] else [((0,0,0),c)]

noncomputable def atom (x y s : ℝ) (u : Term) :=
  x ^ u.1.1 * y ^ u.1.2.1 * s ^ u.1.2.2 * (u.2 : ℝ)

noncomputable def val (x y s : ℝ) (p : Poly) := (p.map (atom x y s)).sum

variable (x y s : ℝ)

@[simp] theorem val_X : val x y s X = x := by simp [val,X,atom]
@[simp] theorem val_Y : val x y s Y = y := by simp [val,Y,atom]
@[simp] theorem val_S : val x y s S = s := by simp [val,S,atom]
@[simp] theorem val_const (c : ℚ) : val x y s (const c) = c := by
  unfold const
  split
  next e => simp [val,e]
  next => simp [val,atom]

end Bolza.Cert
