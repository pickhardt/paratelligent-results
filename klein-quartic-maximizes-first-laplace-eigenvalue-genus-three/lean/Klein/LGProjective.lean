import LGSeam

/-! # PSL₂ transport and the sign of a closed lift -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


namespace Development
open Box.Spin
def PS (A B : Mat) := A = B ∨ A = -B

theorem assoc (A B C : Mat) : mul (mul A B) C = mul A (mul B C) := by
  funext i j; unfold mul;ring

theorem mleft (A : Mat) : mul unit A = A := by
  funext i j;cases i <;> simp [mul,unit]
theorem mright (A : Mat) : mul A unit = A := by
  funext i j;cases j <;> simp [mul,unit]

theorem mneg (A B : Mat) : mul A (-B) = -mul A B := by
  funext i j; simp [mul,neg_add,add_comm]
theorem negm (A B : Mat) : mul (-A) B = -mul A B := by
  funext i j; simp [mul,neg_add,add_comm]

namespace PS
variable {A B C : Mat}

theorem refl (A : Mat) : PS A A := .inl rfl

theorem symm (p : PS A B) : PS B A := by
  rcases p with rfl|rfl
  · exact refl _
  · exact Or.inr (neg_neg _).symm

theorem trans (p : PS A B) (q : PS B C) : PS A C := by
  rcases p with rfl|rfl
  · exact q
  · rcases q with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

theorem left (p : PS A B) (T : Mat) : PS (mul T A) (mul T B) := by
  rcases p with rfl|rfl
  · exact refl _
  · exact Or.inr (mneg _ _)

theorem right (p : PS A B) (T : Mat) : PS (mul A T) (mul B T) := by
  rcases p with rfl|rfl
  · exact refl _
  · exact Or.inr (negm _ _)

theorem normalize {F I : Mat} {L : ℝ} (e : mul I F = unit) (f : mul F I = unit)
    (pos : 0 ≤ trace A) (u : PS (mul F A) (mul (diagonal L) F)) :
    mul F A = mul (diagonal L) F := by
  rcases u with h|h
  · exact h
  · have m := congrArg (mul I) h
    rw [← assoc,e,mleft,mneg] at m
    have t : trace (mul I (mul (diagonal L) F)) = trace (diagonal L) := by
      have c (X Y : Mat) : trace (mul X Y) = trace (mul Y X) := by unfold trace mul;ring
      rw [← assoc,c,← assoc,f,mleft]
    have n : trace A = -trace (diagonal L) := by
      rw [m,← t]
      simp [trace,neg_add,add_comm]
    have p : 0 < trace (diagonal L) := by simp [trace,diagonal];positivity
    linarith only [n,p,pos]

end PS

theorem add (x y : ℝ) : mul (diagonal x) (diagonal y) = diagonal (x+y) := by
  funext i j
  cases i <;> cases j <;> simp [mul,diagonal,mul_add,Real.exp_add]

theorem zero : diagonal 0 = unit := by
  funext i j
  simp [diagonal,unit]

#print axioms PS.normalize
end Development

end
end Klein.Pants.Weave

