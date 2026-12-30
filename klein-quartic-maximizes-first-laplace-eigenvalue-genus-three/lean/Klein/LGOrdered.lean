import LGAction

/-! # Positive representative of a perpendicular development -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}

open Strip Box.Spin
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
variable {d : Deck a} {x : Point}
namespace Development

def Nonnegative (B : Mat) := ∀ i j, 0 ≤ B i j

theorem nonnegative (h : ℝ) (s : ℝ) (p : 0 ≤ s) :
    Nonnegative (mul (diagonal h) (boost s)) := by
  intro i j
  have n (i j : Bool) : 0 ≤ boost s i j := by
    unfold boost
    split
    · exact (cosh_pos _).le
    · exact sinh_nonneg_iff.mpr (by linarith only [p])
  have e (i j : Bool) : 0 ≤ diagonal h i j := by
    unfold diagonal
    split <;> positivity
  exact add_nonneg (mul_nonneg (e _ _) (n _ _)) (mul_nonneg (e _ _) (n _ _))

theorem Nonnegative.mul {A B : Mat} (a : Nonnegative A) (b : Nonnegative B) :
    Nonnegative (mul A B) :=
  fun _ _ => add_nonneg (mul_nonneg (a _ _) (b _ _)) (mul_nonneg (a _ _) (b _ _))

theorem Nonnegative.unit : Nonnegative unit := by
  intro i j
  unfold Weave.unit
  split <;> norm_num

#print axioms nonnegative
end Development
end
end Klein.Pants.Weave

