import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! # Trace expansion for cycles of length three and four

Index the two rows and columns by Boolean values. The j-th bit of
the state selects the j-th row of the cyclic product. -/
namespace Klein.Box.Spin
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

abbrev Mat := Bool → Bool → ℝ

def mul (a b : Mat) : Mat := fun u v => a u false * b false v + a u true * b true v

def trace (a : Mat) := a false false + a true true

theorem cyclic3 (A B C : Mat) :
    (∑ m ∈ range 8, A (m.testBit 0) (m.testBit 1) * B (m.testBit 1) (m.testBit 2) * C (m.testBit 2) (m.testBit 0)) =
      trace (mul (mul A B) C) := by
  simp only [sum_range_succ,sum_range_zero,zero_add]
  change A false false * B false false * C false false +
    A true false * B false false * C false true +
    A false true * B true false * C false false +
    A true true * B true false * C false true +
    A false false * B false true * C true false +
    A true false * B false true * C true true +
    A false true * B true true * C true false +
    A true true * B true true * C true true = _
  unfold trace mul
  ring

theorem cyclic4 (A B C D : Mat) :
    (∑ m ∈ range 16, A (m.testBit 0) (m.testBit 1) * B (m.testBit 1) (m.testBit 2) * C (m.testBit 2) (m.testBit 3) * D (m.testBit 3) (m.testBit 0)) =
      trace (mul (mul (mul A B) C) D) := by
  simp only [sum_range_succ,sum_range_zero,zero_add]
  change A false false * B false false * C false false * D false false +
    A true false * B false false * C false false * D false true +
    A false true * B true false * C false false * D false false +
    A true true * B true false * C false false * D false true +
    A false false * B false true * C true false * D false false +
    A true false * B false true * C true false * D false true +
    A false true * B true true * C true false * D false false +
    A true true * B true true * C true false * D false true +
    A false false * B false false * C false true * D true false +
    A true false * B false false * C false true * D true true +
    A false true * B true false * C false true * D true false +
    A true true * B true false * C false true * D true true +
    A false false * B false true * C true true * D true false +
    A true false * B false true * C true true * D true true +
    A false true * B true true * C true true * D true false +
    A true true * B true true * C true true * D true true = _
  unfold trace mul
  ring

#print axioms cyclic3
#print axioms cyclic4
end
end Klein.Box.Spin
