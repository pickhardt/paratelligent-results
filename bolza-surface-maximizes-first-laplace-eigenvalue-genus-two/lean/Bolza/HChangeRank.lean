import HChangeCoeffs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # An orthonormal pair forces the frame to be nonsingular

Every value of the two sections lies in the image of the frame
matrix off a null set. A row annihilating its two columns thus
has zero integrated squared norm. Orthonormality forces the row
to vanish. No degree or area formula is needed.
-/
namespace Bolza.Crossing
open ChartTensor MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000

theorem det_ne_of_isometric {X : Type} [MeasurableSpace X] {ν : Measure X}
    (v : X → Fin 2 → ℂ) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (iso : ∀ x : Pair ℂ, mass x =
      ∫ p, ‖contract (vec (v p 0) (v p 1)) id x‖^2 ∂ν)
    (values : ∀ᵐ p ∂ν, ∃ w : Fin 2 → ℂ, v p = A.mulVec w) : A.det ≠ 0 := by
  have zero (r s : ℂ) (h : r * A 0 0 + s * A 1 0 = 0)
      (k : r * A 0 1 + s * A 1 1 = 0) : r = 0 ∧ s = 0 := by
    have z : mass (vec r s) = 0 := by
      rw [iso]
      apply integral_eq_zero_of_ae
      filter_upwards [values] with x hx
      obtain ⟨w,e⟩ := hx
      have t : (A.mulVec w) 0 * r + (A.mulVec w) 1 * s = 0 := by
        simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
        linear_combination w 0 * h + w 1 * k
      rw [e]
      change ‖(A.mulVec w) 0 * r + (A.mulVec w) 1 * s‖^2 = 0
      simp [t]
    change ‖r‖^2 + ‖s‖^2 = 0 at z
    exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖s‖]),
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖r‖])⟩
  intro singular
  rw [Matrix.det_fin_two] at singular
  have c₀ := zero (A 1 0) (-A 0 0) (by ring) (by linear_combination -singular)
  have c₁ := zero (A 1 1) (-A 0 1) (by linear_combination singular) (by ring)
  exact one_ne_zero (zero 0 1 (by simp [c₀.1]) (by simp [c₁.1])).2

#print axioms det_ne_of_isometric
end
end Bolza.Crossing
