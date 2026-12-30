import WCouplingAxes
import EighteenLinked
import EighteenFirstMatrix

/-! # Average of the three contraction rows -/
namespace Bolza.Moment.Cross
open Deformation Quasi.Mirrors MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {a : Frame μ} {f : X → State}

theorem aggregate (law : Covariant a f)
    (integrable : ∀ i j, Integrable (fun x => term (f x) i j) μ)
    (β : ℝ) (trace : β = M μ f 0 0 + M μ f 1 1 + M μ f 2 2)
    (w : First.V) {t : ℝ} (ht : 0 < t) (r : Fin 3 → X → ℝ)
    (e : ∀ j, ∀ᵐ x ∂μ,
      r j x = ∑ i, ((2*w i/t)*(-gamma*(w j/t))) * term (f x) i j) :
    t^2 * avg (fun j => ∫ x, r j x ∂μ) = -2*gamma*β/9 * First.sq w := by
  have row (j : Fin 3) : (∫ x, r j x ∂μ) = (2*w j/t)*(-gamma*(w j/t))*(β/3) := by
    rw [integral_congr_ae (e j),integral_finset_sum _ (fun i _ =>
      (integrable i j).const_mul ((2*w i/t)*(-gamma*(w j/t))))]
    simp_rw [integral_const_mul]
    have mat (i : Fin 3) : (∫ x, term (f x) i j ∂μ) = if i = j then β/3 else 0 := by
      rw [trace]
      exact scalar law i j
    simp_rw [mat]
    simp
  rw [avg,row,row,row,First.sq]
  field_simp
  ring

#print axioms aggregate
end
end Bolza.Moment.Cross
