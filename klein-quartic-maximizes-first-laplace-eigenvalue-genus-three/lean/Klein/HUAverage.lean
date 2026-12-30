import HFOrbit

/-! # Integrating the six-dimensional point-evaluation estimate

An invariant nonnegative density gives the same integral for all 168
translates. Sum those equalities first, then apply pointwise covariance. -/
namespace Klein.Core
open MeasureTheory Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {t : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def Orbit.translate (o : Orbit t) (row : Ω → SixVector) (g : Fin 168) (x : Ω) :=
  ‖evaluate (row x) (o.col g)‖^2

def Orbit.Integrals (o : Orbit t) (μ : Measure Ω) (row : Ω → SixVector)
    (e w : Ω → ℝ) : Prop :=
  ∀ g : Fin 168,
    Integrable (fun x => o.translate row g x * w x) μ ∧
      (∫ x, o.translate row g x * w x ∂μ) = ∫ x, e x * w x ∂μ

theorem Orbit.average (o : Orbit t) {row : Ω → SixVector}
    (bound : ∀ x v, ‖evaluate (row x) v‖^2 ≤ 0.51^2 * sqSize v)
    {e w : Ω → ℝ} (uniform : o.Integrals μ row e w)
    (pos : ∀ p, 0 ≤ w p) (hw : Integrable w μ) :
    6*(∫ p, e p * w p ∂μ) ≤ t^2*(0.51^2 * ∫ p, w p ∂μ) := by
  let f (g : Fin 168) (p : Ω) := o.translate row g p*w p
  have hi (g : Fin 168) (_ : g ∈ univ) : Integrable (f g) μ := (uniform g).1
  have eq (g : Fin 168) : (∫ p, f g p ∂μ) = ∫ p, e p * w p ∂μ := (uniform g).2
  have le (p : Ω) : (∑ g, f g p) ≤ 28*t^2*0.51^2*w p := by
    unfold f
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (o.evaluation _ (bound p)) (pos p)
  have h := integral_mono (integrable_finset_sum univ hi) (hw.const_mul (28*t^2*0.51^2)) le
  rw [integral_finset_sum univ hi,integral_const_mul] at h
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith only [h]

#print axioms Orbit.average
end
end Klein.Core
