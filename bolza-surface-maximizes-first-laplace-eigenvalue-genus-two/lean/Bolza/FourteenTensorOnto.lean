import FourteenTensorForms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The column estimate also guarantees the transpose change of
variables is onto, as used in BracketForms.of_regular. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 1300000

def transposeChange (C : Change) : Change where
  toFun := monic C
  map_add' x y := by
    funext i
    simp only [monic,contract,Pi.add_apply]
    ring
  map_smul' a x := by
    funext i
    simp only [monic,contract,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem monic_onto {C : Change} (h : Function.Injective C) :
    Function.Surjective (monic C) := by
  change Function.Surjective (transposeChange C)
  apply LinearMap.injective_iff_surjective.mp
  intro x y he
  change monic C x = monic C y at he
  funext i
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp h (unit i)
  have e : contract x id (unit i) = contract y id (unit i) := by
    rw [← hu,dot,dot,he]
  cases i <;> simpa [unit,contract] using e

theorem monic_onto_of_column {C : Change} {h : ℝ}
    (e : ∀ x : Pair ℂ, ∀ i, ‖x i‖^2 ≤ h * mass (C x)) :
    Function.Surjective (monic C) := by
  apply monic_onto
  intro x y he
  funext i
  have b := e (x-y) i
  rw [map_sub,he,sub_self,Pi.sub_apply] at b
  have k : ‖x i-y i‖^2 = 0 := le_antisymm
    (by simpa [mass,both,square] using b) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp k))

#print axioms monic_onto
#print axioms monic_onto_of_column
end
end Bolza.ChartTensor
