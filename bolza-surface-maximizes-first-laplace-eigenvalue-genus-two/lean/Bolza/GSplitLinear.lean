import GSplitBase
import EighteenBeltrami
import WNormDirections

/-! # The two parts of the period coordinates

The L² estimate for the real part is an equality. The uniform
estimate for the imaginary part comes from the Bergman density. -/
namespace Bolza.Green
open MeasureTheory Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : Fin 3 → Lp ℂ 2 μ}

theorem row_sum (v w : First.V) (a : Fin 3 → ℂ) :
    combine v w a = combine v 0 a + combine 0 w a := by
  unfold combine
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.zero_apply,Complex.ofReal_zero]
  ring

theorem row_sub (v w : First.V) (a : Fin 3 → ℂ) :
    combine v (-w) a = combine v 0 a - combine 0 w a := by
  unfold combine
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply,Pi.zero_apply,Complex.ofReal_zero,Complex.ofReal_neg]
  ring

theorem even_part_cap (v : First.V) (a : Fin 3 → ℂ)
    (bound : avg (fun i => ‖a i‖^2) ≤ 0.095192) :
    ‖combine v 0 a‖ ≤ 0.535 * Real.sqrt (First.sq v) := by
  refine combined a (Real.sqrt_nonneg _) ?_ bound
  rw [Real.sq_sqrt (show 0 ≤ First.sq v by unfold First.sq; positivity)]
  simp [First.sq]

theorem row_norm (hv : Orthonormal ℂ f) (r : X → Fin 3 → ℂ)
    (rep : ∀ i, (f i : X → ℂ) =ᵐ[μ] fun x => r x i)
    (v w : First.V) {T : ℝ} (pos : 0 ≤ T) (size : T^2 = First.sq v + First.sq w) :
    ∃ z : Lp ℂ 2 μ, (z : X → ℂ) =ᵐ[μ] (fun x => combine v w (r x)) ∧ ‖z‖ = T := by
  let c := fun i => (w i:ℂ) - (v i:ℂ)*Complex.I
  refine ⟨∑ i, c i • f i,Quasi.Weight.sum_ae (fun i x => r x i) rep c,?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) pos).mp
  rw [Quasi.Weight.power hv,size,First.sq,First.sq,Fin.sum_univ_three]
  simp [c,Complex.sq_norm,Complex.normSq_apply]
  ring

#print axioms even_part_cap
#print axioms row_norm
end
end Bolza.Green
