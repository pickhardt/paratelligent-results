import SixteenAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Angular energy of a holomorphic coefficient

Uniqueness identifies the Taylor coefficients on all smaller closed
disks. Orthogonality on a circle gives the energy for an arbitrary
finite subseries. Absolute convergence bounds those subseries uniformly
on each circle, allowing passage to the full series by dominated convergence.
-/
namespace Bolza.Disk
open Real MeasureTheory Filter Topology Metric Finset
noncomputable section
set_option maxHeartbeats 2300000

theorem disk_series {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∃ c : ℕ → ℂ, c 0 = f 0 ∧ c 1 = deriv f 0 ∧
      ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun i => z^i * c i) (f z) := by
  obtain ⟨p,hp⟩ := hf.analyticAt (ball_mem_nhds (0:ℂ) zero_lt_one)
  refine ⟨p.coeff, ?_, hp.hasDerivAt.deriv.symm, ?_⟩
  · exact hp.choose_spec.coeff_zero _
  intro z hz
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  have h₀ := (norm_nonneg z).trans_lt hzr
  let R : NNReal := ⟨r,h₀.le⟩
  have hf' : DifferentiableOn ℂ f (closedBall 0 (R:ℝ)) := hf.mono (closedBall_subset_ball hr)
  have hs := hf'.hasFPowerSeriesOnBall (NNReal.coe_pos.mp h₀)
  have h : z ∈ EMetric.ball (0:ℂ) R := by
    rw [Metric.emetric_ball_nnreal, mem_ball_zero_iff]
    exact hzr
  rw [← hp.eq_formalMultilinearSeries hs.hasFPowerSeriesAt] at hs
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,zero_add] using hs.hasSum h

private def term (c : ℕ → ℂ) (t : ℝ) (i : ℕ) (θ : ℝ) : ℂ :=
  circleMap 0 (√t) θ ^ i * c i

private theorem off_diagonal (c : ℕ → ℂ) (t : ℝ) (i j : ℕ) (hne : i ≠ j) :
    (∫ θ in (0:ℝ)..2*π, term c t i θ * star (term c t j θ)) = 0 := by
  let k : ℂ := ((i:ℂ)-j)*Complex.I
  have hk : k ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) Complex.I_ne_zero
  have phase : Complex.exp (k * ((2*π : ℝ):ℂ)) = 1 := by
    rw [show k * ((2*π : ℝ):ℂ) = ((i:ℤ)-j : ℤ) * (2*(π:ℂ)*Complex.I) by
      unfold k; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have e (θ : ℝ) :
      term c t i θ * star (term c t j θ) =
        (((√t:ℝ):ℂ)^i*c i*(((√t:ℝ):ℂ)^j*star (c j))) * Complex.exp (k*θ) := by
    simp only [term, circleMap, zero_add, Complex.star_def, map_pow, map_mul,
      Complex.conj_ofReal, map_natCast, ← Complex.exp_conj, Complex.conj_I, mul_pow,
      ← Complex.exp_nat_mul]
    rw [show k * θ = i * ((θ:ℂ) * Complex.I) + j * ((θ:ℂ)*(-Complex.I)) by
      unfold k; ring, Complex.exp_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hk, phase]
  simp

private theorem diagonal (c : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    (∫ θ in (0:ℝ)..2*π, term c t i θ * star (term c t i θ)) =
      ((2*π*(‖c i‖^2*t^i):ℝ):ℂ) := by
  have e (θ : ℝ) : term c t i θ * star (term c t i θ) = ((‖c i‖^2*t^i:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,term,norm_mul,mul_pow,
      norm_pow, norm_circleMap_zero,abs_of_nonneg (sqrt_nonneg _),← pow_mul,
      Nat.mul_comm i, pow_mul,Real.sq_sqrt ht,mul_comm]
  simp_rw [e]
  rw [intervalIntegral.integral_const,sub_zero,Complex.real_smul,← Complex.ofReal_mul]

private theorem parseval_finite (c : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) (s : Finset ℕ) :
    (∫ θ in (0:ℝ)..2*π, ‖∑ i ∈ s, term c t i θ‖^2) =
      (2*π) * ∑ i ∈ s, ‖c i‖^2*t^i := by
  have d (i j : ℕ) :
      IntervalIntegrable (fun θ => term c t i θ * star (term c t j θ)) volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    unfold term circleMap
    fun_prop
  have inner (i : ℕ) :
      IntervalIntegrable (fun θ => ∑ j ∈ s, term c t i θ * star (term c t j θ))
        volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    unfold term circleMap
    fun_prop
  have expand (θ : ℝ) : ((‖∑ i ∈ s, term c t i θ‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, term c t i θ * star (term c t j θ) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, star_sum, sum_mul_sum]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, mul_sum,Complex.ofReal_sum]
  simp_rw [expand]
  rw [intervalIntegral.integral_finset_sum (fun i _ => inner i)]
  refine sum_congr rfl ?_
  intro i hi
  rw [intervalIntegral.integral_finset_sum (fun j _ => d i j),
      sum_eq_single_of_mem i hi (fun j _ h => off_diagonal c t i j h.symm)]
  exact diagonal c ht i

/-- The coefficients in the radial power series of the angular mean of
the squared norm are the squared norms of the Taylor coefficients. -/
theorem angular {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∃ c : ℕ → ℂ, c 0 = f 0 ∧ c 1 = deriv f 0 ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        HasSum (fun i => ‖c i‖^2 * t^i) (average (fun z => ‖f z‖^2) t) := by
  obtain ⟨c,h₀,h₁,h⟩ := disk_series hf
  refine ⟨c,h₀,h₁,?_⟩
  intro t ht hlt
  have ht' : √t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa)
  have circle (θ : ℝ) :
      HasSum (fun i => term c t i θ) (f (circleMap 0 (√t) θ)) := by
    apply h
    rw [norm_circleMap_zero, abs_of_nonneg (sqrt_nonneg _)]
    exact ht'
  have summ := (circle 0).summable.norm
  let b := ∑' i, ‖term c t i 0‖
  let G := fun (s : Finset ℕ) (θ : ℝ) => ‖∑ i ∈ s, term c t i θ‖^2
  let g := fun θ => ‖f (circleMap 0 (√t) θ)‖^2
  let μ := volume.restrict (Set.Ioc (0:ℝ) (2*π))
  have m (s : Finset ℕ) : AEStronglyMeasurable (G s) μ := by
    apply Continuous.aestronglyMeasurable
    unfold G term circleMap
    fun_prop
  have bd (s : Finset ℕ) (θ : ℝ) : ‖G s θ‖ ≤ b^2 := by
    unfold G
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (summ.sum_le_tsum s (fun _ _ => norm_nonneg _))
    exact le_of_eq (sum_congr rfl (fun i _ => by
      simp only [term, norm_mul, norm_pow, norm_circleMap_zero]))
  have hlim (θ : ℝ) : Tendsto (fun s => G s θ) atTop (𝓝 (g θ)) :=
    (show Tendsto _ atTop _ from (circle θ)).norm.pow 2
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have e := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := atTop) (F := G) (f := g) (fun _ => b^2)
    (Eventually.of_forall m)
    (Eventually.of_forall fun s => Eventually.of_forall (bd s))
    (integrable_const _) (Eventually.of_forall hlim)
  have le : (0:ℝ) ≤ 2*π := by positivity
  change Tendsto (fun s => ∑ i ∈ s, ‖c i‖^2 * t^i) atTop (𝓝 (average _ t))
  unfold average
  rw [intervalIntegral.integral_of_le le]
  apply (e.div_const (2*π)).congr'
  filter_upwards with s
  change (∫ θ in Set.Ioc (0:ℝ) (2*π), ‖∑ i ∈ s, term c t i θ‖^2) / (2*π) = _
  rw [← intervalIntegral.integral_of_le le, parseval_finite c ht, mul_div_cancel_left₀ _ (by positivity)]

#print axioms angular
end
end Bolza.Disk
