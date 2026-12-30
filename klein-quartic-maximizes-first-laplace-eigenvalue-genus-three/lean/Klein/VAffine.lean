import UMapping
import QHHolo
import QCLift

/-! Read the standard affine coordinates from a Hermitian line projector.
A map with one nonstationary affine coordinate is a projective immersion. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

namespace AffineMap

def coords (j : Fin 3) (y : KleinCurve) : Triple := fun i => y.val i j / y.val j j

theorem normalized {y : KleinCurve} {j : Fin 3} (h : y.val j j ≠ 0) :
    coords j y j = 1 := div_self h

theorem represents {y : KleinCurve} {j : Fin 3} (h : y.val j j ≠ 0) :
    ∃ e : Cone (coords j y), ofCone (coords j y) e = y := by
  obtain ⟨m,p,hp,rfl⟩ := y
  let y := ofCone p hp
  change projector p j j ≠ 0 at h
  have n : p j ≠ 0 := by
    intro z
    exact h (by simp [projector,z])
  have eq : coords j y = (p j)⁻¹ • p := by
    funext i
    change (p i * conj (p j) / weight p) / (p j * conj (p j) / weight p) = _
    rw [div_div_div_cancel_right₀ (weight_ne p hp.1),
      mul_div_mul_right _ _ ((map_ne_zero _).mpr n),Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have c : Cone (coords j y) := by
    rw [eq]
    exact ⟨smul_ne_zero (inv_ne_zero n) hp.1,by simp [klein_smul,hp.2]⟩
  exact ⟨c,(ofCone_eq c hp).mpr ⟨_,inv_ne_zero n,eq⟩⟩

theorem minor {p v : Triple} {i j : Fin 3} (e : p j = 1) (d : v j = 0)
    (h : v i ≠ 0) : regular p v := by
  by_contra! bad
  unfold regular at bad
  push_neg at bad
  have a := bad ![1,0,0]
  have b := bad ![0,1,0]
  have c := bad ![0,0,1]
  simp [wedge,det] at a b c
  fin_cases j <;> fin_cases i <;> simp at e d h <;> simp [e,d] at a b c <;>
    apply h <;> assumption

end AffineMap

/-- Standard affine description of a holomorphic local isomorphism.
The input has no homogeneous lift or choice of automorphy factor. -/
structure AffineMap where
  point : ℂ → KleinCurve
  charts : ∀ x, ‖x‖ < 1 → ∃ (U : Set ℂ) (j : Fin 3), IsOpen U ∧ x ∈ U ∧
    (∀ z ∈ U, (point z).val j j ≠ 0) ∧
    (∀ i, DifferentiableOn ℂ (fun z => AffineMap.coords j (point z) i) U) ∧
    ∀ z ∈ U, ∃ i, _root_.deriv (fun t => AffineMap.coords j (point t) i) z ≠ 0

#print axioms AffineMap.represents
#print axioms AffineMap.minor
end
end Klein.Stability.Tiles.Triangulation
