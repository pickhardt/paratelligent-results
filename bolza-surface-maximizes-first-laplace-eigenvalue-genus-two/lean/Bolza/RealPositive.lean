import GeoBolza

/-! The orientation of the moving period plane.

On the reference segment the periods are moments of a positive measure
supported on [0,1]. Hence their absolute values decrease with the power
of x. This bounds the two conjugate coefficients without any bilinear
identity. The error estimates for the moving frame then force positivity
on its first column. -/
namespace Bolza.Geo
open PC PeriodHodge
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500

namespace Arc
open PC.RoundPath

private def ab (t : ℝ) : ℂ := 1/2 + (Real.cos t:ℂ)/2

private theorem ab_real (t : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ab t = x := by
  refine ⟨1/2+Real.cos t/2,by linarith [Real.neg_one_le_cos t],
    by linarith [Real.cos_le_one t],?_⟩
  unfold ab
  push_cast
  rfl

private theorem outside_norm (j : ℕ) (t : ℝ) :
    outside j (ab t) = (‖outside j (ab t)‖ : ℂ) := by
  obtain ⟨x,hx,_,e⟩ := ab_real t
  have s : (x:ℂ)-I ∈ Complex.slitPlane := Or.inr (by simp)
  have pair : R (x+I) = conj (R (x-I)) := by
    have v : (x:ℂ)+I = conj ((x:ℂ)-I) := by simp
    rw [v,R,R,Complex.log_conj _ (Complex.slitPlane_arg_ne_pi s),← Complex.exp_conj,
      map_div₀,← one_add_one_eq_two,map_add,map_one]
  have real : R (x+1) = (Real.exp (Real.log (x+1)/2) : ℂ) := by
    rw [R,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_log (by linarith)]
    norm_num
  rw [e,outside,mul_assoc,pair,Complex.mul_conj,Complex.normSq_eq_norm_sq,real,
    ← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem cont (j : ℕ) : Continuous (fun t => ‖outside j (ab t)‖) := by
  have c : Continuous ab := by unfold ab; fun_prop
  apply Continuous.norm
  apply continuous_iff_continuousAt.mpr
  intro t
  have h : ‖ab t - 1/2‖ < 1 := by
    have h' := inner_cosine t
    rw [Metric.mem_ball,dist_eq_norm] at h'
    exact h'.trans (by norm_num)
  exact (outside_diff j h).continuousAt.comp (f := ab) (x := t) c.continuousAt

private theorem moment (j : ℕ) :
    ‖PC.round.period j 0‖ = ∫ t in (0:ℝ)..2*Real.pi, ‖outside j (ab t)‖ := by
  have e : (∫ t in (0:ℝ)..2*Real.pi, outside j (ab t)) =
      (∫ t in (0:ℝ)..2*Real.pi, (‖outside j (ab t)‖ : ℂ)) :=
    intervalIntegral.integral_congr (fun t _ => outside_norm j t)
  rw [round_integral,norm_mul,Complex.norm_I,one_mul]
  change ‖∫ t in (0:ℝ)..2*Real.pi, outside j (ab t)‖ = _
  rw [e,intervalIntegral.integral_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall (by positivity)
      (fun t => norm_nonneg _))]

theorem decreasing {j k : ℕ} (h : k ≤ j) :
    ‖PC.round.period j 0‖ ≤ ‖PC.round.period k 0‖ := by
  rw [moment,moment]
  refine intervalIntegral.integral_mono (by positivity) ((cont j).intervalIntegrable _ _)
    ((cont k).intervalIntegrable _ _) (fun t => ?_)
  obtain ⟨x,hx,le,e⟩ := ab_real t
  simp only [e,outside,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx le h) (norm_nonneg _)

end Arc

private theorem reconstruction (a : Parameters) (j : Fin 2) :
    Fixed.column a j = a.C 0 j.val • Fixed.form 0 + a.C 1 j.val • Fixed.form 1 +
      a.C 2 j.val • Fixed.form 2 + a.C 3 j.val • Fixed.form 3 := by
  let B := Cycle.periodBasis circles circles_independent
  have coord (i : Fin 4) : B.repr (Fixed.periods (Fixed.column a j)) i = a.C i.val j.val := by
    rw [← Fixed.entry_column a i.val j i.isLt,Fixed.entry,LinearMap.comp_apply,
      Cycle.readPeriod,dif_pos i.isLt,Basis.coord_apply]
  have mark (i : Fin 4) : Fixed.periods (Fixed.form i.val) = B i := by
    rw [Fixed.reference round_nonzero]
    unfold B Cycle.periodBasis
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have h : ∑ i : Fin 4, a.C i.val j.val • Fixed.form i.val = Fixed.column a j := by
    apply Fixed.bijective.1
    rw [map_sum]
    simp_rw [map_smul,mark,← coord]
    exact B.sum_repr _
  rw [Fin.sum_univ_four] at h
  exact h.symm

private theorem signature_re (v : Cohom) :
    (omega v (reflect v)).re =
      ‖v.1 0‖^2 + ‖v.1 1‖^2 - (‖v.2 0‖^2 + ‖v.2 1‖^2) := by
  change ((v.1 0 * conj (v.1 0) + v.1 1 * conj (v.1 1)) -
    (conj (v.2 0)*v.2 0 + conj (v.2 1)*v.2 1)).re = _
  rw [mul_comm (conj (v.2 0)),mul_comm (conj (v.2 1))]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem conjugate_bound {i j : ℕ} (h : i ≤ j) {c : ℂ} (hc : ‖c‖ ≤ 0.03) :
    ‖c * (Fixed.scale * PC.round.period j 0 / conj (PC.round.period i 0))‖^2 ≤
      0.03^2 * normalization := by
  have b : ‖Fixed.scale * PC.round.period j 0 / conj (PC.round.period i 0)‖ ≤ ‖Fixed.scale‖ := by
    rw [norm_div,Complex.norm_conj,norm_mul,div_le_iff₀ (norm_pos_iff.mpr (round_nonzero i))]
    exact mul_le_mul_of_nonneg_left (Arc.decreasing h) (norm_nonneg _)
  rw [norm_mul,← Fixed.size,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul hc b (norm_nonneg _) (by norm_num)) _

private theorem margin (S u v w z : ℝ) (h : 1.42812 ≤ S)
    (hu : 0.999^2*S ≤ u^2) (hw : w^2 ≤ 0.03^2*S) (hz : z^2 ≤ 0.03^2*S) :
    1.42 < u^2 + v^2 - (w^2 + z^2) := by
  linarith only [h,hu,hw,hz,sq_nonneg v]

/-- The real pairing on the first transported period has a uniform
positive margin throughout the coefficient box. -/
theorem column_lower (a : Parameters) :
    1.42 < (omega (Fixed.column a 0) (reflect (Fixed.column a 0))).re := by
  have h0 : ‖a.C 0 0 - 1‖ ≤ 505029/1000000000 := by
    simpa [eps] using a.enclosed 0 0 (by decide) (by decide)
  have h2 : ‖a.C 2 0‖ ≤ 5908722/1000000000 := by
    simpa [eps] using a.enclosed 2 0 (by decide) (by decide)
  have h3 : ‖a.C 3 0‖ ≤ 26058323/1000000000 := by
    simpa [eps] using a.enclosed 3 0 (by decide) (by decide)
  have a0 : 0.999 ≤ ‖a.C 0 0‖ := by
    have b := norm_sub_norm_le (1:ℂ) (a.C 0 0)
    rw [norm_one,norm_sub_rev] at b
    linarith only [h0,b]
  have hol : 0.999^2 * normalization ≤ ‖a.C 0 0 * Fixed.scale‖^2 := by
    rw [norm_mul,mul_pow,Fixed.size]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a0 _)
      (le_trans (by norm_num) size_lower)
  have b2 := conjugate_bound (show 1 ≤ 2 by decide)
    (show ‖a.C 2 0‖ ≤ 0.03 by linarith only [h2])
  have b3 := conjugate_bound (show 0 ≤ 3 by decide)
    (show ‖a.C 3 0‖ ≤ 0.03 by linarith only [h3])
  rw [signature_re,reconstruction]
  simp [Fixed.form,Pi.single_apply]
  simp only [norm_mul,norm_div,Complex.norm_conj] at hol b3 b2
  exact margin _ _ _ _ _ size_lower hol b3 b2

theorem column_positive_direct (a : Parameters) :
    0 < (omega (Fixed.column a 0) (reflect (Fixed.column a 0))).re :=
  lt_trans (by norm_num) (column_lower a)

#print axioms Arc.decreasing
#print axioms column_lower
#print axioms column_positive_direct
end
end Bolza.Geo
