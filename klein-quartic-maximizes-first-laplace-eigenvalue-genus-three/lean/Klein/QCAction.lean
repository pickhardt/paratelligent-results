import QCLift

/-! The projective equation controls the action on the canonical
coordinates. The determinant from the three by three volume form
cancels the multiplier of the defining equation. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 26000

def paint (A : M) (p : Triple) : Triple := fun i => ∑ j, A i j * p j

theorem paint_smul (A : M) (a : ℂ) (p : Triple) : paint A (a • p) = a • paint A p := by
  funext i
  simp [paint,mul_sum,mul_left_comm]

theorem paint_add (A : M) (p v : Triple) : paint A (p + v) = paint A p + paint A v := by
  funext i
  simp [paint,mul_add,sum_add_distrib]

theorem paint_wedge (A : M) (p v w : Triple) :
    wedge (paint A p) (paint A v) (paint A w) = det A * wedge p v w := by
  simp [wedge,paint,det,Fin.sum_univ_three]
  ring

theorem paint_dK {A : M} (eq : ∀ p, klein (paint A p) = det A * klein p)
    (p w : Triple) : dK (paint A p) (paint A w) = det A * dK p w := by
  apply (klein_diff (paint A p) (paint A w)).unique
  apply ((klein_diff p w).const_mul (det A)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    change _ = det A * klein (p + t • w)
    rw [← eq,paint_add,paint_smul]

namespace Tangent
variable {p v : Triple} (h : Tangent p v) {A : M} (ha : det A ≠ 0)
    (eq : ∀ z, klein (paint A z) = det A * klein z)
include h ha eq

theorem transform : Tangent (paint A p) (paint A v) := by
  obtain ⟨w,hw⟩ := h.immersion
  have j : wedge (paint A p) (paint A v) (paint A w) ≠ 0 := by
    rw [paint_wedge]
    exact mul_ne_zero ha hw
  refine ⟨?_,by rw [eq,h.curve,mul_zero],by rw [paint_dK eq,h.tangent,mul_zero],_,j⟩
  intro t
  exact j (by simp [t,wedge,det])

theorem equivariant : canonical (paint A p) (paint A v) = paint A (canonical p v) := by
  have u := (h.transform ha eq).adjunction (paint A (normal p))
  rw [paint_wedge,paint_dK eq,normal_dK h.ne,mul_one,mul_comm (det A)] at u
  rw [canonical,canonical,paint_smul,← mul_right_cancel₀ ha u]
  rfl

theorem transport {a : ℂ} (hα : a ≠ 0) (b c : ℂ) :
    canonical (a • paint A p) ((a*b) • paint A v + c • paint A p) =
      b • paint A (canonical p v) := by
  rw [(h.transform ha eq).scale hα,h.equivariant ha eq]

theorem reverse {a : ℂ} (hα : a ≠ 0) (b c : ℂ) :
    canonical (a • paint A (conjugate p))
      ((a*b) • paint A (conjugate v) + c • paint A (conjugate p)) =
      b • paint A (conjugate (canonical p v)) := by
  rw [h.conj_tangent.transport ha eq hα,h.conj_value]

end Tangent
#print axioms Tangent.transport
#print axioms Tangent.reverse
end
end Klein.Stability.Symmetry.Canonical
