import HBStress
import HBCollar

/-! # The order-eight class operator

One action by conjugation serves both signs. Its normalized class
sum has opposite eigenvalues on the two summands. The sign test
therefore removes the unwanted summand. The perturbation is transported
by the same isometries.
-/
namespace Klein.Stability
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Column Finset
abbrev Action := ℕ → CMat →ₗ[ℝ] CMat

def signedSum (U : Action) (b : Bool) (A : CMat) : CMat := fun i j =>
  classFactor b * ∑ k ∈ range 42, U (k+1) A i j

theorem signedAdd (U : Action) (b : Bool) (A B : CMat) :
    signedSum U b (A+B) = signedSum U b A + signedSum U b B := by
  funext i j
  simp only [signedSum,map_add,Pi.add_apply,sum_add_distrib,mul_add]

theorem signedOpposite (U : Action) (b : Bool) (A : CMat) :
    signedSum U (!b) A = -signedSum U b A := by
  have e : classFactor (!b) = -classFactor b := by
    cases b <;> simp [classFactor,neg_div]
  funext i j
  simp only [signedSum,e,neg_mul,Pi.neg_apply]

def filtered (U : Action) (b : Bool) (A : CMat) :=
  projected b (fun k => U k A)

theorem filteredSub (U : Action) (b : Bool) (A B : CMat) :
    filtered U b (A-B) = filtered U b A - filtered U b B := by
  funext i j
  simp only [filtered,projected,map_sub,Pi.sub_apply,sum_sub_distrib]
  ring

structure Response (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  twist : Twist H
  part : Bool → H
  split : twist.vector = part true + part false
  orth : ⟪part true,part false⟫ = 0
  scale : Bool → ℝ
  variation : Bool → CMat
  schur : ∀ b, frob (variation b) = |scale b| * ‖part b‖
  U : Action
  id : ∀ A, U 0 A = A
  unitary : ∀ k < 43, ∀ A, frob (U k A) = frob A
  character : ∀ b, signedSum U b (variation b) = variation b

namespace Response
variable (a : Response H)

def total := a.variation true + a.variation false
def retained (b : Bool) := (a.variation b + a.variation b) + (a.variation b + a.variation b)

theorem part_le (b : Bool) : ‖a.part b‖ ≤ ‖a.twist.vector‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [a.split,norm_add_sq_real,a.orth]
  cases b <;> linarith only [sq_nonneg ‖a.part true‖,sq_nonneg ‖a.part false‖]

theorem operator (b : Bool) : filtered a.U b (a.total + a.total) = a.retained b := by
  have u (A : CMat) : filtered a.U b A = A + signedSum a.U b A := by
    change (fun i j => a.U 0 A i j + signedSum a.U b A i j) = _
    rw [a.id]
    rfl
  have v : signedSum a.U b (a.variation (!b)) = -a.variation (!b) := by
    have k := a.character (!b)
    rw [signedOpposite] at k
    exact neg_eq_iff_eq_neg.mp k
  rw [u,signedAdd,total,signedAdd,retained]
  cases b
  · change signedSum a.U false (a.variation true) = -a.variation true at v
    rw [v,a.character];abel
  · change signedSum a.U true (a.variation false) = -a.variation false at v
    rw [v,a.character];abel

theorem retained_bound (b : Bool) :
    frob (a.retained b) ≤ 2 * (2*|a.scale b| * ‖a.part b‖) := by
  let A := a.variation b
  apply (frob_triangle (A+A) (A+A)).trans
  have t : frob (A+A) ≤ frob A + frob A := frob_triangle A A
  unfold A at t ⊢
  linarith only [t,a.schur b]

def perturb (b : Bool) (F : CMat) :
    ClassPerturbation (filtered a.U b F) b (2*|a.scale b| * ‖a.part b‖)
      (frob (F-(a.total+a.total))) where
  retained := a.retained b
  defects := fun k => a.U k (F-(a.total+a.total))
  target := a.retained_bound b
  isometry k h := (a.unitary k h _).le
  formula := by
    change _ = a.retained b + filtered a.U b (F-(a.total+a.total))
    rw [filteredSub,a.operator]
    abel

#print axioms perturb
end Response
end
end Klein.Stability
