import Frame
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Klein
set_option maxHeartbeats 2000000
/-- Pairing the residual with the projected column. The actual estimate
of the residual and the norm of the projection are analytic inputs. -/
structure Projection (g : ℝ) where
  l : ℝ
  normY : ℝ
  decimal : 2.67793290664786 < l ∧ l < 2.67793290664787
  size : 30 ≤ normY
  residual : |g-l| *normY^2 ≤ (1/10^39 + 6/10^26)*normY

theorem Projection.interval {g : ℝ} (p : Projection g) :
    2.6779329066 < g ∧ g < 2.6779329067 := by
  have h : 0 < p.normY := by linarith [p.size]
  have e : |g-p.l| *p.normY ≤ 1/10^39 + 6/10^26 := by
    apply le_of_mul_le_mul_right _ h
    simpa only [pow_two, mul_assoc] using p.residual
  have r := mul_le_mul_of_nonneg_left p.size (abs_nonneg (g-p.l))
  constructor <;> linarith only [p.decimal.1,p.decimal.2,e,r,le_abs_self (g-p.l),
    neg_le_abs (g-p.l)]

/-- Each class test measures four times the norm of one component.
The common scale applies on the entire irreducible summand. -/
structure ClassTest where
  scale : ℝ
  twist : ℝ
  observed : ℝ
  error : ℝ
  size : twist ≤ 1.28
  nonneg : 0 ≤ scale
  computed : 280 < observed
  projection : error ≤ 0.25
  transfer : observed ≤ 4*scale*twist + 6*error + 1/10^30

theorem ClassTest.slope (c : ClassTest) : 54 ≤ c.scale := by
  linarith only [c.computed,c.projection,c.transfer,mul_le_mul_of_nonneg_left c.size c.nonneg]

open Finset

/-- In a basis diagonalizing the first variation, d is the diagonal
of the remainder D. Both D and L+D are positive semidefinite. -/
structure DiagonalData (normL trD : ℝ) where
  e : ℕ → ℝ
  d : ℕ → ℝ
  traceFree : (∑ i ∈ range 8, e i) = 0
  traceD : (∑ i ∈ range 8, d i) = trD
  frobenius : normL^2 = ∑ i ∈ range 8, (e i)^2
  psd : ∀ i ∈ range 8, 0 ≤ d i
  test : ∀ i ∈ range 8, 0 ≤ e i + d i

private theorem concentration (x : ℕ → ℝ) (h : ∀ i ∈ range 8, 0 ≤ x i) :
    (∑ i ∈ range 8, (x i)^2) ≤ (∑ i ∈ range 8, x i)^2 := by
  rw [pow_two, ← scaleSum]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (single_le_sum h hi) (h i hi)

theorem DiagonalData.bound {n d : ℝ} (p : DiagonalData n d) : n^2 ≤ 2*d^2 := by
  have a := concentration p.d p.psd
  have b := concentration (fun i => p.e i + p.d i) p.test
  rw [p.traceD] at a
  rw [sum_add_distrib,p.traceFree,p.traceD,zero_add] at b
  rw [p.frobenius,two_mul]
  apply le_trans _ (add_le_add b a)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  dsimp only; linarith only [mul_nonneg (p.psd i hi) (p.test i hi)]

structure Variation (t : ℝ) (a b : ClassTest) where
  x : ℝ
  y : ℝ
  normL : ℝ
  trD : ℝ
  split : x^2 + y^2 = t^2
  orthogonal : normL^2 = (a.scale*x)^2 + (b.scale*y)^2
  diag : DiagonalData normL trD
  trace : trD ≤ (370/(1-0.51*t) + 2.69*58/(1-(0.51*t)^2))*t^2

theorem excludeVariation {t : ℝ} {a b : ClassTest} (v : Variation t a b)
    (ht : 0 < t) (hu : t ≤ 0.065) : False := by
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 54) a.slope 2
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 54) b.slope 2
  have lower : 54^2*t^2 ≤ v.normL^2 := by
    rw [v.orthogonal, ← v.split, mul_add, mul_pow, mul_pow]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have h1 : 370/(1-0.51*t) ≤ 383 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have ht2 := pow_le_pow_left₀ ht.le hu 2
  have h2 : 2.69*58/(1-(0.51*t)^2) ≤ 157 := by
    apply (div_le_iff₀ (by linarith only [ht2])).mpr
    linarith only [ht2]
  have upper : v.trD ≤ 36*t := by
    linarith only [v.trace,mul_le_mul_of_nonneg_right (add_le_add h1 h2) (sq_nonneg t),
      mul_le_mul_of_nonneg_right hu ht.le,ht]
  have pos : 0 ≤ v.trD := v.diag.traceD ▸ sum_nonneg v.diag.psd
  linarith only [lower, v.diag.bound, pow_le_pow_left₀ pos upper 2, pow_pos ht 2]

#print axioms DiagonalData.bound
#print axioms Projection.interval
#print axioms excludeVariation
end Klein
