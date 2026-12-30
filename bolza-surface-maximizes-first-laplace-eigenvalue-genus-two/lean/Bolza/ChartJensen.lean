import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Bolza
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

/-- In the coefficient tensor Hilbert space the symmetrized tensor square
is the average of its permutations. Each permuted copy of the normalized
tensor square is a unit vector. -/
structure TensorAverage where
  H : Type
  [group : NormedAddCommGroup H]
  [space : NormedSpace ℝ H]
  n : ℕ
  pos : 0 < n
  copy : Fin n → H
  unit : ∀ i, ‖copy i‖ = 1

attribute [instance] TensorAverage.group TensorAverage.space

def TensorAverage.symm (t : TensorAverage) : t.H := (t.n:ℝ)⁻¹ • ∑ i, t.copy i

theorem TensorAverage.contract (t : TensorAverage) : ‖t.symm‖ ≤ 1 := by
  have p : 0 < (t.n:ℝ) := by exact_mod_cast t.pos
  rw [symm,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ p]
  refine le_trans (norm_sum_le _ _) ?_
  simp [t.unit]

/-- For a nonzero homogeneous form, w = ρp is the pullback of its
normalized spherical density. All integrals here use probability area
on the surface. The norm identity encodes the spherical beta integral. -/
structure ChartMoments (D : ℕ) (R B V : ℝ) where
  X : Type
  [space : MeasurableSpace X]
  ν : Measure X
  [prob : IsProbabilityMeasure ν]
  U : X → ℝ
  w : X → ℝ
  positive : ∀ x, 0 ≤ U x ∧ 0 ≤ w x
  intU : Integrable U ν
  intW : Integrable w ν
  intProd : Integrable (fun x => U x * w x) ν
  intVar : Integrable (fun x => (U x - 2)^2) ν
  intSq : Integrable (fun x => w x ^ 2) ν
  intPow : Integrable (fun x => U x ^ (D+2) * w x) ν
  mean : ∫ x, U x ∂ν = 2
  mass : ∫ x, w x ∂ν = 1
  variance : ∫ x, (U x - 2)^2 ∂ν ≤ V
  ρ : X → ℝ
  p : X → ℝ
  density : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 2.74
  pullback : ∀ x, w x = ρ x * p x
  intSphere : Integrable (fun x => ρ x * p x ^ 2) ν
  tensor : TensorAverage
  betaSq : ∫ x, ρ x * p x ^ 2 ∂ν = (D+1:ℝ)^2 / (2*D+1:ℝ) * ‖tensor.symm‖^2
  normId : R^2 * (∫ x, U x ^ (D+2) * w x ∂ν) = 2 * (D+1:ℝ) * B^2

attribute [instance] ChartMoments.space ChartMoments.prob
namespace ChartMoments
variable {D : ℕ} {R B V : ℝ} (m : ChartMoments D R B V)

theorem second : ∫ x, m.w x ^ 2 ∂m.ν ≤ 2.74 * (D+1:ℝ)^2 / (2*D+1:ℝ) := by
  have le := integral_mono m.intSq (m.intSphere.const_mul (2.74:ℝ)) (by
    intro x
    change m.w x ^ 2 ≤ 2.74 * (m.ρ x * m.p x ^ 2)
    rw [m.pullback,mul_pow,sq (m.ρ x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (m.density x).2 (m.density x).1) (sq_nonneg _))
  rw [integral_const_mul,m.betaSq] at le
  have q : ‖m.tensor.symm‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) m.tensor.contract
  refine le.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) q) (by norm_num)

/-- Young's inequality applied to the centered functions. The scale c
is rational, avoiding any need to approximate a square root. -/
theorem weighted (c t : ℝ) (hc : 0 < c) (hv : V ≤ 0.00554)
    (ht : 2*c*t ≤ 4*c - 0.00554 - c^2 * (2.74*(D+1:ℝ)^2 / (2*D+1:ℝ) - 1)) :
    t ≤ ∫ x, m.U x * m.w x ∂m.ν := by
  have i := m.intVar.add (m.intSq.const_mul (c^2))
  have j := i.add (m.intProd.const_mul (2*c))
  have k := (m.intU.const_mul (2*c)).add (m.intW.const_mul (2*c^2+4*c))
  have le := integral_mono (k.sub (integrable_const (4*c+c^2))) j (by
    intro x
    simp only [Pi.sub_apply,Pi.add_apply]
    nlinarith only [sq_nonneg (m.U x - 2 + c*(m.w x - 1))])
  rw [integral_sub' k (integrable_const _), integral_add' (m.intU.const_mul _)
      (m.intW.const_mul _), integral_add' i (m.intProd.const_mul _),
      integral_add' m.intVar (m.intSq.const_mul _), integral_const,
      measureReal_univ_eq_one,one_smul] at le
  simp only [integral_const_mul,m.mass,m.mean] at le
  apply le_of_mul_le_mul_left _ (show 0 < 2*c by positivity)
  linarith only [le,m.variance,hv,ht,mul_le_mul_of_nonneg_left m.second (sq_nonneg c)]

/-- Jensen via the supporting line of the power at t. -/
theorem jensen (t a : ℝ) (ha : 0 ≤ a) (hmean : t ≤ ∫ x, m.U x * m.w x ∂m.ν)
    (support : ∀ u : ℝ, 0 ≤ u → a*u - (a*t - t^(D+2)) ≤ u^(D+2)) :
    R^2 * t^(D+2) ≤ 2 * (D+1:ℝ) * B^2 := by
  have le := integral_mono ((m.intProd.const_mul a).sub
    (m.intW.const_mul (a*t - t^(D+2)))) m.intPow (by
      intro x
      simp only [Pi.sub_apply]
      rw [← mul_assoc,← sub_mul]
      exact mul_le_mul_of_nonneg_right (support _ (m.positive x).1) (m.positive x).2)
  rw [integral_sub' (m.intProd.const_mul _) (m.intW.const_mul _),
    integral_const_mul,integral_const_mul,m.mass] at le
  rw [← m.normId]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  linarith only [le,mul_le_mul_of_nonneg_left hmean ha]

end ChartMoments

structure Bombieri (g f var : ℝ) where
  R3 : ℝ
  R5 : ℝ
  g_nonneg : 0 ≤ g
  f_nonneg : 0 ≤ f
  third : R3 ≠ 0 → Nonempty (ChartMoments 2 R3 g var)
  fifth : R5 ≠ 0 → Nonempty (ChartMoments 4 R5 f var)

namespace Bombieri

theorem factors {g f var : ℝ} (b : Bombieri g f var) (hv : var < 0.00554) :
    b.R3 ≤ 0.714*g ∧ b.R5 ≤ 0.535*f := by
  have hg := b.g_nonneg
  have hf := b.f_nonneg
  constructor
  · by_cases z : b.R3 = 0
    · rw [z]; positivity
    obtain ⟨m⟩ := b.third z
    have a := m.weighted 0.03754 1.8524 (by norm_num) hv.le (by norm_num)
    have e := m.jensen 1.8524 (4*1.8524^3) (by norm_num) a (by
      intro u hu
      have w : 0 ≤ (u-1.8524)^2 * (u^2+2*1.8524*u+3*1.8524^2) := by positivity
      norm_num
      nlinarith only [w])
    norm_num at e
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [e,sq_nonneg g]
  · by_cases z : b.R5 = 0
    · rw [z]; positivity
    obtain ⟨m⟩ := b.fifth z
    have a := m.weighted 0.02895 1.8086 (by norm_num) hv.le (by norm_num)
    have e := m.jensen 1.8086 (6*1.8086^5) (by norm_num) a (by
      intro u hu
      have w : 0 ≤ (u-1.8086)^2 *
          (u^4+2*1.8086*u^3+3*1.8086^2*u^2+4*1.8086^3*u+5*1.8086^4) := by positivity
      norm_num
      nlinarith only [w])
    norm_num at e
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [e,sq_nonneg f]

theorem bounds {g f var : ℝ} (b : Bombieri g f var) (hg : g < 0.104)
    (hf : f < 7.82) (hv : var < 0.00554) :
    b.R3 ≤ 0.714*0.104 ∧ b.R5 ≤ 0.535*7.82 := by
  obtain ⟨a,c⟩ := b.factors hv
  constructor <;> linarith only [a,c,hg,hf]

#print axioms bounds
end Bombieri
end
end Bolza
