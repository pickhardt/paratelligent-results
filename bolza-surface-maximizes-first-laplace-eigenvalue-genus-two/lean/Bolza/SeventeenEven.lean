import SixteenEven

/-! # The reflected profile on the signed normal interval

With a single signed coordinate the negative side contributes the
derivative of the reflected test. Its minus sign matches the odd
derivative of the profile, including at zero. -/
namespace Bolza.Tube.Eigenmode
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

variable {ξ : ℝ} (e : Eigenmode ξ)

private theorem split_zero {f : ℝ → ℝ} (h : ContinuousOn f (Icc (-1:ℝ) 1)) :
    (∫ t in (-1:ℝ)..1, f t) =
      (∫ t in (0:ℝ)..1, f (-t)) + ∫ t in (0:ℝ)..1, f t := by
  have l := h.mono (Icc_subset_Icc_right zero_le_one)
  have r := h.mono (Icc_subset_Icc_left (by norm_num : (-1:ℝ) ≤ 0))
  rw [intervalIntegral.integral_comp_neg f, neg_zero,
    intervalIntegral.integral_add_adjacent_intervals
      (l.intervalIntegrable_of_Icc (by norm_num)) (r.intervalIntegrable_of_Icc zero_le_one)]

private theorem weight_even (t : ℝ) : weight (-t) = weight t := by
  rw [weight, mul_neg, Real.cosh_neg, weight]

theorem signed_mean :
    R * (∫ t in (-1:ℝ)..1, e.profile t * weight t) = 2 * e.a * Real.sinh R := by
  have h : Continuous (fun t => e.profile t * weight t) :=
    e.profile_C1.continuous.mul weight_cont
  have j : (∫ t in (0:ℝ)..1, e.profile t * weight t) =
      (∫ t in (0:ℝ)..1, e.f t * weight t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [e.profile_val t (by rwa [uIcc_of_le zero_le_one] at ht)]
  rw [split_zero h.continuousOn]
  simp only [e.profile_even, weight_even, j, mul_add, e.f_mean]
  ring

theorem profile_deriv_neg (x : ℝ) :
    deriv e.profile (-x) = -deriv e.profile x := by
  have d := (e.profile_C1.differentiable le_rfl (-x)).hasDerivAt.comp x
    (hasDerivAt_id' x).neg
  have g : HasDerivAt e.profile (-deriv e.profile (-x)) x := by
    simpa only [Function.comp_def, e.profile_even, mul_neg, mul_one] using d
  rw [g.deriv, neg_neg]

private theorem half_weak (g v : ℝ → ℝ)
    (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (R * v x) x)
    (hc : ContinuousOn v (Icc (0:ℝ) 1)) :
    (∫ t in (0:ℝ)..1, (deriv e.profile t / R) * v t * weight t) =
      ξ * (∫ t in (0:ℝ)..1, (e.profile t - e.a) * g t * weight t) := by
  have w := e.weak g (fun x => R * v x) h (continuousOn_const.mul hc)
  have hr : R ≠ 0 := by norm_num [R]
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (w.trans (congrArg (fun a : ℝ => R^2 * ξ * a) ?_))
  · apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [e.profile_deriv t (by rwa [uIcc_of_le zero_le_one] at ht)]
    have hw := (weight_pos t).ne'
    field_simp
    ring
  · apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [e.profile_val t (by rwa [uIcc_of_le zero_le_one] at ht)]

theorem signed_weak (g v : ℝ → ℝ)
    (h : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt g (R * v x) x)
    (hc : ContinuousOn v (Icc (-1:ℝ) 1)) :
    (∫ t in (-1:ℝ)..1, (deriv e.profile t / R) * v t * weight t) =
      ξ * (∫ t in (-1:ℝ)..1, (e.profile t - e.a) * g t * weight t) := by
  have sub : Icc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc_left (by norm_num)
  have m : MapsTo (fun t : ℝ => -t) (Icc (0:ℝ) 1) (Icc (-1) 1) :=
    fun x hx => ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans zero_le_one⟩
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => g (-u)) (R * (-v (-t))) t := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (h (-t) (m ht)).comp t (hasDerivAt_id' t).neg
  have l := e.half_weak (fun u => g (-u)) (fun u => -v (-u)) dg
    (hc.comp continuous_neg.continuousOn m).neg
  have r := e.half_weak g v (fun t ht => h t (sub ht)) (hc.mono sub)
  have cg : ContinuousOn g (Icc (-1:ℝ) 1) :=
    fun x hx => (h x hx).continuousAt.continuousWithinAt
  have d := (contDiff_one_iff_deriv.mp e.profile_C1).2
  have c₁ : ContinuousOn (fun t => (deriv e.profile t / R) * v t * weight t)
      (Icc (-1:ℝ) 1) :=
    (((d.div_const R).continuousOn.mul hc).mul weight_cont.continuousOn)
  have c₂ : ContinuousOn (fun t => (e.profile t - e.a) * g t * weight t)
      (Icc (-1:ℝ) 1) :=
    (((e.profile_C1.continuous.sub continuous_const).continuousOn.mul cg).mul
      weight_cont.continuousOn)
  rw [split_zero c₁, split_zero c₂, mul_add]
  apply congrArg₂ (· + ·) _ r
  simpa only [e.profile_deriv_neg, e.profile_even, weight_even, neg_div, neg_mul, mul_neg] using l

#print axioms signed_mean
#print axioms signed_weak

end
end Bolza.Tube.Eigenmode
