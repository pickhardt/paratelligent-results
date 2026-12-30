import HBClass

/-! # The two class projections from a single variation

On harmonic directions the normalized central character sum is an
orthogonal involution. Its signed spaces are orthogonal and their
images transform by the same character. A scalar Schur identity is
needed only for vectors in one signed space.
-/
namespace Klein.Stability
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Column

structure Symmetry (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  twist : Twist H
  tangent : Submodule ℝ H
  geometric : twist.vector ∈ tangent
  J : H →ₗ[ℝ] H
  invariant : ∀ x ∈ tangent, J x ∈ tangent
  involution : ∀ x ∈ tangent, J (J x) = x
  orthogonal : ∀ x ∈ tangent, ∀ y ∈ tangent, ⟪J x,J y⟫ = ⟪x,y⟫
  L : H →ₗ[ℝ] CMat
  U : Action
  id : ∀ A, U 0 A = A
  unitary : ∀ k < 43, ∀ A, frob (U k A) = frob A
  intertwine : ∀ x ∈ tangent, signedSum U true (L x) = L (J x)
  scale : Bool → ℝ
  schur : ∀ (b : Bool) x, x ∈ tangent → J x = (if b then x else -x) →
    frob (L x)^2 = scale b ^ 2 * ‖x‖^2

namespace Symmetry
variable (s : Symmetry H)

def part (b : Bool) (x : H) : H :=
  (1/2:ℝ) • (x + if b then s.J x else -s.J x)

theorem mem (b : Bool) (x : H) (h : x ∈ s.tangent) : s.part b x ∈ s.tangent := by
  apply s.tangent.smul_mem
  apply s.tangent.add_mem h
  split
  · exact s.invariant x h
  · exact s.tangent.neg_mem (s.invariant x h)

theorem split (x : H) : x = s.part true x + s.part false x := by
  simp only [part,if_true,Bool.false_eq_true,if_false,← smul_add]
  rw [show x + s.J x + (x + -s.J x) = (2:ℝ) • x by rw [two_smul];abel,smul_smul]
  norm_num

theorem eigen (b : Bool) (x : H) (h : x ∈ s.tangent) :
    s.J (s.part b x) = if b then s.part b x else -s.part b x := by
  cases b <;> simp [part,s.involution x h,smul_neg,add_comm]

theorem orth (x : H) (h : x ∈ s.tangent) : ⟪s.part true x,s.part false x⟫ = 0 := by
  have t := s.orthogonal _ (s.mem true x h) _ (s.mem false x h)
  rw [s.eigen true x h,s.eigen false x h,if_pos rfl,if_neg (by decide),inner_neg_right] at t
  linarith only [t]

theorem norm (b : Bool) (x : H) (h : x ∈ s.tangent) :
    frob (s.L (s.part b x)) = |s.scale b| * ‖s.part b x‖ := by
  have e := s.schur b _ (s.mem b x h) (s.eigen b x h)
  have p : 0 ≤ |s.scale b| * ‖s.part b x‖ := by positivity
  have d : frob (s.L (s.part b x)) ^ 2 = (|s.scale b| * ‖s.part b x‖)^2 := by
    rw [mul_pow,sq_abs,e]
  exact le_antisymm (le_of_sq_le_sq d.le p) (le_of_sq_le_sq d.ge (frob_zero_le _))

theorem character (b : Bool) (x : H) (h : x ∈ s.tangent) :
    signedSum s.U b (s.L (s.part b x)) = s.L (s.part b x) := by
  have t := s.intertwine _ (s.mem b x h)
  rw [s.eigen b x h] at t
  cases b
  · rw [if_neg (by decide),map_neg] at t
    change signedSum s.U (!true) _ = _
    rw [signedOpposite,t,neg_neg]
  · exact t

def response : Response H where
  twist := s.twist
  part b := s.part b s.twist.vector
  split := s.split _
  orth := s.orth _ s.geometric
  scale := s.scale
  variation b := s.L (s.part b s.twist.vector)
  schur b := s.norm b _ s.geometric
  U := s.U
  id := s.id
  unitary := s.unitary
  character b := s.character b _ s.geometric

theorem total : s.response.total = s.L s.twist.vector := by
  change s.L (s.part true _) + s.L (s.part false _) = _
  rw [← map_add,← s.split]

#print axioms response
end Symmetry
end
end Klein.Stability
