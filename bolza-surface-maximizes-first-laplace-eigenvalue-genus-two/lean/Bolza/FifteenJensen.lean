import FifteenAverage

/-! # From spherical moments to the chart inequalities

The bounded area density controls the square of the pulled-back
weight. Its product with the canonical density is then integrable
by the elementary inequality 2ab ≤ a²+b². No regularity or boundedness
of either density separately is needed for this last step.
-/
namespace Bolza.Crossing
open MeasureTheory
set_option maxHeartbeats 1800000

theorem to_moments {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {U ρ p : Ω → ℝ} {D : ℕ} {R B V : ℝ}
    (hu : ∀ x, 0 ≤ U x) (hp : ∀ x, 0 ≤ p x)
    (hd : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 2.74)
    (hi : Integrable (fun x => U x ^ 2) ν) (hm : (∫ x, U x ∂ν) = 2)
    (hv : (∫ x, (U x-2)^2 ∂ν) = V)
    (iw : Integrable (fun x => ρ x * p x) ν) (mw : (∫ x, ρ x * p x ∂ν) = 1)
    (isq : Integrable (fun x => ρ x * p x ^ 2) ν)
    (sq : (∫ x, ρ x * p x ^ 2 ∂ν) ≤ ((D:ℝ)+1)^2 / (2*D+1:ℝ))
    (ip : Integrable (fun x => U x ^ (D+2) * (ρ x * p x)) ν)
    (n : R^2 * (∫ x, U x ^ (D+2) * (ρ x * p x) ∂ν) = 2 * (D+1:ℝ) * B^2) :
    Nonempty (ChartMoments D R B V) := by
  have hU : Integrable U ν := Integrable.of_integral_ne_zero (by rw [hm]; norm_num)
  have hw (x : Ω) : 0 ≤ ρ x * p x := mul_nonneg (hd x).1 (hp x)
  have hvar : Integrable (fun x => (U x-2)^2) ν := by
    have e (x : Ω) : (U x-2)^2 = U x^2 - 4*U x + 4 := by ring
    simp_rw [e]
    exact (hi.sub' (hU.const_mul 4)).add (integrable_const _)
  have hw2 : Integrable (fun x => (ρ x * p x)^2) ν := by
    apply (isq.const_mul (2.74:ℝ)).mono'
    · simp_rw [pow_two]
      exact iw.aestronglyMeasurable.mul iw.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, pow_two (ρ x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hd x).2 (hd x).1) (sq_nonneg _)
  have hprod : Integrable (fun x => U x * (ρ x * p x)) ν := by
    apply (hi.add hw2).mono' (hU.aestronglyMeasurable.mul iw.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro x
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu x) (hw x)), Pi.add_apply, Pi.mul_apply]
    nlinarith only [sq_nonneg (U x - ρ x * p x), mul_nonneg (hu x) (hw x)]
  obtain ⟨t,ht⟩ := average_of_bound _ _
    (integral_nonneg fun x => mul_nonneg (hd x).1 (sq_nonneg (p x))) (by positivity) sq
  exact ⟨{
    X := Ω, ν := ν, U := U, w := fun x => ρ x * p x
    positive := fun x => ⟨hu x,hw x⟩
    intU := hU, intW := iw, intProd := hprod, intVar := hvar, intSq := hw2, intPow := ip
    mean := hm, mass := mw, variance := hv.le
    ρ := ρ, p := p, density := hd, pullback := fun _ => rfl, intSphere := isq
    tensor := t, betaSq := ht, normId := n }⟩

#print axioms to_moments
end Bolza.Crossing
