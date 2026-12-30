import FifteenBasis
import FifteenNorm
import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Orthogonality of the bracket to total derivatives

M(a,b,c,d) is the real integral of Aₐ Bᵦ times the conjugate of C꜀ Dᵈ.
The four factors are raised in the unit disk convention, with lowering
constant n(n+1). Only integration by parts on successive weights enters.
-/
namespace Bolza.Crossing.Moment
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℝ
def down (n : ℕ) : ℝ := n * ((n:ℝ)+1)
def bin (i r : ℕ) : ℝ := ((i+1).choose r : ℝ) * ((i+1).choose (i-r) : ℝ)
def coef (i r : ℕ) : ℝ := (-1:ℝ)^r * bin i r

structure Adjoint (M : Table) : Prop where
  left : ∀ a b c d, a+b+1 = c+d →
    M (a+1) b c d + M a (b+1) c d =
    down c * M a b (c-1) d + down d * M a b c (d-1)
  right : ∀ a c d, a = c+d →
    M (a+1) 0 (c+1) d + M (a+1) 0 c (d+1) = down (a+1) * M a 0 c d

def row (M : Table) (i a b : ℕ) := ∑ s ∈ range (i+1), coef i s * M a b s (i-s)
def pairing (M : Table) (i : ℕ) := ∑ r ∈ range (i+1), coef i r * row M i r (i-r)

theorem balance (i r : ℕ) (hr : r < i) :
    coef i (r+1) * down (r+1) = -coef i r * down (i-r) := by
  have p : ((i+1).choose (r+1) : ℝ) * ((r:ℝ)+1) =
      ((i+1).choose r : ℝ) * ((i:ℝ)+1-r) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (i+1) r)
    push_cast [Nat.cast_sub (show r ≤ i+1 by omega)] at e
    exact e
  have q : ((i+1).choose (i-r) : ℝ) * ((i:ℝ)-r) =
      ((i+1).choose (i-(r+1)) : ℝ) * ((r:ℝ)+2) := by
    have e := Nat.choose_succ_right_eq (i+1) (i-(r+1))
    rw [show i-(r+1)+1 = i-r by omega,show i+1-(i-(r+1)) = r+2 by omega] at e
    rw [← Nat.cast_sub hr.le]
    exact_mod_cast e
  unfold coef bin down
  rw [pow_succ]
  push_cast [Nat.cast_sub hr.le]
  linear_combination
    (-(-1:ℝ)^r * ((i+1).choose (i-(r+1)) : ℝ) * ((r:ℝ)+2)) * p +
    ((-1:ℝ)^r * ((i+1).choose r : ℝ) * ((i:ℝ)+1-r)) * q

variable {M : Table} (h : Adjoint M)
include h

theorem Adjoint.cancel (a b : ℕ) :
    row M (a+b+1) (a+1) b + row M (a+b+1) a (b+1) = 0 := by
  let i := a+b+1
  unfold row
  rw [← sum_add_distrib]
  have split : ∀ r ∈ range (i+1),
      coef i r * M (a+1) b r (i-r) + coef i r * M a (b+1) r (i-r) =
      coef i r * down r * M a b (r-1) (i-r) + coef i r * down (i-r) * M a b r (i-r-1) := by
    intro r hr
    rw [← mul_add,h.left a b r (i-r) (by have := mem_range.mp hr; unfold i at *;omega),
      mul_add,mul_assoc,mul_assoc]
  rw [sum_congr rfl split,sum_add_distrib]
  rw [sum_range_succ' (fun r => coef i r * down r * M a b (r-1) (i-r)) i,
    sum_range_succ (fun r => coef i r * down (i-r) * M a b r (i-r-1)) i]
  have d0 : down 0 = 0 := by simp [down]
  simp only [Nat.sub_self,d0,mul_zero,zero_mul,add_zero]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro r hr
  rw [balance i r (mem_range.mp hr),Nat.add_sub_cancel,← Nat.sub_sub]
  ring

theorem Adjoint.reflect (a b : ℕ) :
    row M (a+b) a b = (-1:ℝ)^b * row M (a+b) (a+b) 0 := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have e := h.cancel a b
    rw [show a+b+1 = (a+1)+b by omega] at e
    rw [ih] at e
    rw [pow_succ,show a+(b+1) = (a+1)+b by omega]
    linear_combination e

#print axioms Adjoint.reflect
end
end Bolza.Crossing.Moment
