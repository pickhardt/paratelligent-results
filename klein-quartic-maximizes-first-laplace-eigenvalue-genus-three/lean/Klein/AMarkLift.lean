import AMarkAxis

/-! # Trace and signed conjugation identities in the spin cover -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

namespace SpinLift
local infixl:70 " ⬝ " => Axis.mul

variable {X Y Z F U V : Matrix2} {H : Type} [Group H]

theorem unsigned (hne : determinant Z = 1) (e : Z ⬝ X = Y ⬝ Z) :
    tr X = tr Y := by
  calc
    tr X = tr (adj Z ⬝ (Z ⬝ X)) := by rw [← assoc,inv_mul hne,left]
    _ = tr Y := by rw [e,trace_cyclic,assoc,mul_inv hne,right]

theorem trace_eq (hf : determinant F = 1) (e : signedEq (X ⬝ F) (F ⬝ U)) :
    |tr X| = |tr U| := by
  rcases e with e|e
  · rw [unsigned hf e.symm]
  · rw [← neg_right] at e
    rw [← unsigned hf e.symm,show tr (opp U) = -tr U by simp [tr,opp,add_comm],abs_neg]

theorem compose (e : signedEq (X ⬝ F) (F ⬝ U)) (p : signedEq (Y ⬝ F) (F ⬝ V)) :
    signedEq (X ⬝ Y ⬝ F) (F ⬝ (U ⬝ V)) := by
  rw [assoc,← assoc F]
  rcases p with p|p <;> rcases e with e|e
  · left; rw [p,← assoc,e]
  · right; rw [p,← assoc,e,neg_left]
  · right; rw [p,neg_right,← assoc,e]
  · left; rw [p,neg_right,← assoc,e,neg_left]; apply matrix_ext <;> simp [opp]

theorem undo (e : signedEq (X ⬝ F) (F ⬝ U))
    (k : Y ⬝ X = eye) (p : U ⬝ V = eye) :
    signedEq (Y ⬝ F) (F ⬝ V) := by
  have a : Y ⬝ ((X ⬝ F) ⬝ V) = F ⬝ V := by
    rw [← assoc,← assoc,k,left]
  rcases e with e|e
  · left
    rwa [e,assoc F,p,right] at a
  · right
    rw [e,neg_left,assoc F,p,right,neg_right] at a
    rw [← a]
    apply matrix_ext <;> simp [opp]

structure Representation (H : Type) [Group H] where
  rho : H → Matrix2
  det : ∀ x, determinant (rho x) = 1
  mult : ∀ x y, rho (x*y) = rho x ⬝ rho y

namespace Representation
variable (D : Representation H)

theorem ident : D.rho 1 = eye := by
  apply cancel_left (D.det 1)
  rw [← D.mult,one_mul,right]

theorem inverse (x : H) : D.rho x⁻¹ = adj (D.rho x) := by
  apply cancel_left (D.det x)
  rw [← D.mult,mul_inv_cancel,D.ident,mul_inv (D.det x)]

theorem rev_trace (x : H) : tr (D.rho x⁻¹) = tr (D.rho x) := by
  rw [D.inverse,tr,tr,adj];exact add_comm _ _

theorem conjugate {x y : H} (e : ∃ z, z*x = y*z) : tr (D.rho x) = tr (D.rho y) := by
  obtain ⟨z,h⟩ := e
  apply unsigned (D.det z)
  rw [← D.mult,← D.mult,h]

theorem spin_inverse {d : Primitive.Lifted.V} (hd : Primitive.Lifted.unit d) {r : ℝ} {x : H}
    (e : signedEq (D.rho x ⬝ F) (F ⬝ spin d r)) :
    signedEq (D.rho x⁻¹ ⬝ F) (F ⬝ spin d (-r)) := by
  apply undo e
  · rw [← D.mult,inv_mul_cancel,D.ident]
  · rw [spin_add hd,add_neg_cancel,spin_zero]

#print axioms spin_inverse
end Representation
end SpinLift
end
end Klein.Spline.Deck.Patches.Window

