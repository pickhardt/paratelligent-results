import SysMoments
import Cluster
namespace Klein.Sys
open Quad Real
set_option maxHeartbeats 1800000

noncomputable def weighted (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, f x * cosh (R*x)

/-- Weighted Neumann variational principle on [0,R], written in x = r/R.
The variance is multiplied by the mass to avoid a small denominator. -/
def Neumann (ξ : ℝ) : Prop :=
  ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → Continuous f' →
    ξ * R^2 * (weighted (fun x => f x ^ 2) * weighted (fun _ => 1) - (weighted f)^2) ≤
      weighted (fun x => f' x ^ 2) * weighted (fun _ => 1)

theorem polynomial (p : Poly) {ξ : ℝ} (h : Neumann ξ) :
    ξ * R^2 * (moment (mul p p) * moment [1] - (moment p)^2) ≤
      moment (mul (der p) (der p)) * moment [1] := by
  have v := h (ev p) (ev (der p)) (hasDeriv p)
    (continuous_iff_continuousAt.mpr fun x => (hasDeriv (der p) x).continuousAt)
  have wt (f : Poly) : weighted (fun x => ev f x ^ 2) = moment (mul f f) := by
    simp only [weighted,moment,evalMul,pow_two]
  have mi : weighted (fun _ => 1) = moment [1] := by simp [weighted,moment,ev]
  rw [wt,wt,mi] at v
  exact v

/-- The exact antiderivative certificates give room even at 2.677930. -/
theorem rayleigh {ξ : ℝ} (h : Neumann ξ) : ξ < 2.677930 := by
  have sm := mul_le_mul square.1 mass.1 (by norm_num) (by linarith only [square.1])
  have pm := pow_le_pow_left₀ (show 0 ≤ moment trial by linarith only [mean.1]) mean.2 2
  have dm := mul_le_mul energy.2 mass.2 (by linarith only [mass.1]) (by norm_num)
  have r := polynomial trial h
  unfold R at r
  by_contra! bad
  have v : 0 ≤ moment (mul trial trial) * moment [1] - moment trial ^ 2 := by
    linarith only [sm,pm]
  have c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bad (sq_nonneg (1.879296:ℝ))) v
  linarith only [sm,pm,dm,r,c]

theorem below {ξ lam : ℝ} (h : Neumann ξ) (gap : G ≤ lam) : ξ < lam := by
  unfold G at gap
  linarith [rayleigh h]

#print axioms rayleigh
end Klein.Sys
