import GLMoments
import LocalClass
/-! # Retaining the eigenvalue deficit in the trace comparison

Move the proposed loss times the undeformed mass to the diagonal
remainder. Both diagonal vectors then have the same nonnegative sum.
The square norm argument only uses that sum and the zero trace. -/
namespace Klein.Stability
open Finset MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def loss (t : ℝ) := (38.18*t - 540*t^2)/1450

theorem linear_loss {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.065) :
    0.0021*t ≤ loss t := by
  unfold loss
  linarith only [ht,mul_le_mul_of_nonneg_left hu ht]

theorem stress_large {t : ℝ} (a b : ClassTest) (x y : ℝ) (e : ℕ → ℝ)
    (split : x^2 + y^2 = t^2)
    (norm : (∑ i ∈ range 8, (e i)^2) = (a.scale*x)^2 + (b.scale*y)^2) :
    54^2*t^2 ≤ ∑ i ∈ range 8, (e i)^2 := by
  rw [norm,← split,mul_add,mul_pow,mul_pow]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a.slope 2) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) b.slope 2) (sq_nonneg _))

theorem deficit {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.065)
    (e U V B : ℕ → ℝ) (trace : (∑ i ∈ range 8, e i) = 0)
    (large : 54^2*t^2 ≤ ∑ i ∈ range 8, (e i)^2)
    (u0 : ∀ i ∈ range 8, 0 ≤ U i) (v0 : ∀ i ∈ range 8, 0 ≤ V i)
    (b0 : ∀ i ∈ range 8, 0 ≤ B i)
    (us : (∑ i ∈ range 8, U i) ≤ 58*t^2) (vs : (∑ i ∈ range 8, V i) ≤ 185*t^2)
    (bs : (∑ i ∈ range 8, B i) ≤ 1450)
    (test : ∀ i ∈ range 8, 0 ≤ e i +
      (2/(1-0.51*t)*V i + 2.69/(1-(0.51*t)^2)*U i + loss t*B i)) : False := by
  have h : 0 < 1-0.51*t := by linarith
  have h₂ : 0 < 1-(0.51*t)^2 := by linarith only [pow_le_pow_left₀ ht.le hu 2]
  have p : 0 ≤ loss t := (mul_nonneg (by norm_num) ht.le).trans (linear_loss ht.le hu)
  let d := fun i => 2/(1-0.51*t)*V i + 2.69/(1-(0.51*t)^2)*U i + loss t*B i
  have pos (i : ℕ) (hi : i ∈ range 8) : 0 ≤ d i :=
    add_nonneg (add_nonneg (mul_nonneg (div_nonneg (by norm_num) h.le) (v0 i hi))
      (mul_nonneg (div_nonneg (by norm_num) h₂.le) (u0 i hi))) (mul_nonneg p (b0 i hi))
  have first : 2/(1-0.51*t)*185 ≤ 383 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ h).mpr (by linarith)
  have second : 2.69/(1-(0.51*t)^2)*58 ≤ 157 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ h₂).mpr (by linarith only [pow_le_pow_left₀ ht.le hu 2])
  have cap : (∑ i ∈ range 8, d i) ≤ 38.18*t := by
    simp only [d,sum_add_distrib,scaleSum]
    have E := mul_le_mul_of_nonneg_left bs p
    have capE : loss t * 1450 = 38.18*t - 540*t^2 := by unfold loss; ring
    linarith only [E,capE,mul_le_mul_of_nonneg_left vs (div_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le),
      mul_le_mul_of_nonneg_left us (div_nonneg (by norm_num : (0:ℝ) ≤ 2.69) h₂.le),
      mul_le_mul_of_nonneg_right first (sq_nonneg t),mul_le_mul_of_nonneg_right second (sq_nonneg t)]
  have sq : 0 ≤ ∑ i ∈ range 8, (e i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  let diag : DiagonalData (Real.sqrt (∑ i ∈ range 8, (e i)^2)) (∑ i ∈ range 8, d i) :=
    ⟨e,d,trace,rfl,Real.sq_sqrt sq,pos,test⟩
  have m := diag.bound
  rw [Real.sq_sqrt sq] at m
  linarith only [large,m,pow_le_pow_left₀ (sum_nonneg pos) cap 2,pow_pos ht 2]

#print axioms deficit
end
end Klein.Stability
