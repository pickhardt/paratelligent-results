import JMSchur

/-! # The same equivariant variation in the mirror and arbitrary directions

The six-dimensional maps act on complex matrices by the very
monomial transports used in the numerical class tests. The frame
places the two tangent blocks in the geometric Hilbert space. -/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

open ComplexColumn
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Calibration (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  frame : TangentFrame H
  matrix : Datum
  mirror : Twist H
  tangent : mirror.vector ∈ LinearMap.range frame.put

namespace Calibration
variable (a : Calibration H)

def symmetry : Symmetry H where
  twist := a.mirror
  tangent := LinearMap.range a.frame.put
  geometric := a.tangent
  J := a.frame.J
  invariant := a.frame.preserve
  involution := a.frame.twice
  orthogonal := a.frame.iso
  L := a.matrix.combine.comp a.frame.get
  U := transports
  id _ := rfl
  unitary := ComplexColumn.norm
  intertwine := by
    intro x h
    obtain ⟨z,rfl⟩ := h
    rw [LinearMap.comp_apply,LinearMap.comp_apply,a.frame.read,a.frame.flip,a.frame.read]
    exact a.matrix.filtered z
  scale := a.matrix.scale
  schur := by
    intro b x h j
    obtain ⟨z,rfl⟩ := h
    rw [LinearMap.comp_apply,a.frame.read,a.frame.norm]
    apply a.matrix.measure z b
    have p := congrArg a.frame.get j
    rw [a.frame.flip,a.frame.read,apply_ite a.frame.get,map_neg,a.frame.read] at p
    exact p

theorem invariants {v : H} (hv : v ∈ a.symmetry.tangent) :
    (∑ i ∈ range 8, (a.symmetry.L v i i).re) = 0 ∧
    ∃ x y : ℝ, x^2+y^2=‖v‖^2 ∧
      Column.frob (a.symmetry.L v)^2 =
        (|a.symmetry.scale true| * x)^2 + (|a.symmetry.scale false| * y)^2 := by
  change v ∈ LinearMap.range a.frame.put at hv
  obtain ⟨z,rfl⟩ := hv
  have h : a.symmetry.L (a.frame.put z) = a.matrix.combine z := by
    change a.matrix.combine (a.frame.get (a.frame.put z)) = _
    rw [a.frame.read]
  rw [h,a.frame.norm]
  exact ⟨a.matrix.traceless z,a.matrix.split z⟩

#print axioms symmetry
#print axioms invariants
end Calibration
end
end Klein.Stability
