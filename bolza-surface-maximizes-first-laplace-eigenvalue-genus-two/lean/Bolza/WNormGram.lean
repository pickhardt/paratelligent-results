import WNormLaw
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # From the component integrals to orthonormality over the complex numbers -/
namespace Bolza.Quasi.Weight
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : Fin 3 → X ≃ᵐ X} {w : Fin 3 → X → ℂ}

theorem Law.gram (mp : ∀ i, MeasurePreserving (g i) μ μ) (h : Law μ g w)
    (norm : ∀ i, (∫ x, ‖w i x‖^2 ∂μ) = 1) (i j : Fin 3) :
    pairing μ w i j = if i = j then 1 else 0 := by
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl,diag,norm i,Complex.ofReal_one]
  · rw [if_neg eq]
    exact h.cross mp i j eq

theorem Law.orthonormal (mp : ∀ i, MeasurePreserving (g i) μ μ) (h : Law μ g w)
    (norm : ∀ i, (∫ x, ‖w i x‖^2 ∂μ) = 1)
    (u : Fin 3 → Lp ℂ 2 μ) (hu : ∀ i, (u i : X → ℂ) =ᵐ[μ] w i) : Orthonormal ℂ u := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← h.gram mp norm i j,L2.inner_def,pairing]
  apply integral_congr_ae
  filter_upwards [hu i,hu j] with x e f
  rw [e,f,RCLike.inner_apply,Complex.star_def,mul_comm]

theorem Law.uniform_norm (mp : ∀ i, MeasurePreserving (g i) μ μ) (h : Law μ g w)
    (u : Fin 3 → Lp ℂ 2 μ) (hu : ∀ i, (u i : X → ℂ) =ᵐ[μ] w i) (i j : Fin 3) :
    ‖u i‖ = ‖u j‖ := by
  have e (k : Fin 3) : ‖u k‖^2 = ∫ x, ‖w k x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu k] with x e
    rw [e,real_inner_self_eq_norm_sq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [e,e]
  linarith only [h.uniform mp i,h.uniform mp j]

theorem sup_square [IsFiniteMeasure μ] (u : Lp ℂ ⊤ μ) :
    Integrable (fun x => ‖u x‖^2) μ :=
  ((Lp.memLp u).mono_exponent (show (2:ENNReal) ≤ ⊤ from le_top)).norm.integrable_sq

#print axioms Law.gram
#print axioms Law.orthonormal
#print axioms Law.uniform_norm
#print axioms sup_square
end
end Bolza.Quasi.Weight
