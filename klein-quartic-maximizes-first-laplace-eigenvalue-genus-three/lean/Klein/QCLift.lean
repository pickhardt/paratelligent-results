import QCAdjoint

/-! Independence of the projective lift and naturality under complex conjugation. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
open scoped ComplexConjugate

def conjugate (p : Triple) : Triple := fun i => conj (p i)

theorem dK_scale (a : ℂ) (p w : Triple) : dK (a • p) w = a^3 * dK p w := by
  simp [dK,kleinGrad,Fin.sum_univ_three]
  ring

theorem wedge_scale (a b c : ℂ) (p v w : Triple) :
    wedge (a • p) ((a*b) • v + c • p) w = a^2*b*wedge p v w := by
  simp [wedge,det]
  ring

theorem dK_conjugate (p v : Triple) :
    dK (conjugate p) (conjugate v) = conj (dK p v) := by
  simp [dK,kleinGrad,conjugate,Fin.sum_univ_three,map_ofNat]

theorem wedge_conjugate (p v w : Triple) :
    wedge (conjugate p) (conjugate v) (conjugate w) = conj (wedge p v w) := by
  simp [wedge,det,conjugate]

namespace Tangent
variable {p v : Triple} (h : Tangent p v)
include h

theorem scale {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    canonical (a • p) ((a*b) • v + c • p) = b • canonical p v := by
  have e := normal_dK (smul_ne_zero ha h.ne)
  rw [dK_scale] at e
  have r : residue (a • p) ((a*b) • v + c • p) * a = b * residue p v := by
    unfold residue
    rw [wedge_scale,h.adjunction]
    unfold residue
    linear_combination b*wedge p v (normal p)*e
  rw [canonical,canonical,smul_smul,r,smul_smul]

theorem conj_tangent : Tangent (conjugate p) (conjugate v) where
  ne := by
    intro he
    apply h.ne
    funext i
    simpa [conjugate] using congrFun he i
  curve := by simpa [klein,conjugate] using congrArg conj h.curve
  tangent := by rw [dK_conjugate,h.tangent,map_zero]
  immersion := by
    obtain ⟨w,hw⟩ := h.immersion
    exact ⟨conjugate w,by rw [wedge_conjugate];simpa using hw⟩

theorem conj_value : canonical (conjugate p) (conjugate v) = conjugate (canonical p v) := by
  have e := h.conj_tangent.adjunction (conjugate (normal p))
  rw [dK_conjugate,normal_dK h.ne,map_one,mul_one,wedge_conjugate] at e
  rw [canonical,← e]
  funext i
  simp [canonical,residue,conjugate]

end Tangent

#print axioms Tangent.scale
#print axioms Tangent.conj_value
end
end Klein.Stability.Symmetry.Canonical
