import PVClassical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! # The inverse Jacobian of a gradient flow
For the nonnegative Laplacian, div(grad u) = -f. Liouville's formula
for the backward flow gives the positive sign below. -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 340000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {f u w : X → ℝ}

def density (φ : ℝ → X → X) (f : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  Real.exp (∫ s in (0:ℝ)..t, f (φ (-s) x))

structure Flow (μ : Measure X) (f u w : X → ℝ) where
  φ : ℝ → X → X
  c : Continuous (Function.uncurry φ)
  start : ∀ x, φ 0 x = x
  law : ∀ t, Measure.map (φ t) μ = μ.withDensity (fun x => ENNReal.ofReal (density φ f t x))
  bounded : ∃ L : ℝ≥0, ∀ x, LipschitzWith L (fun t => φ t x)
  speed : ∀ x, Tendsto (fun t => dist x (φ t x) / t) (𝓝[>] (0:ℝ)) (𝓝 (w x))
  chain : ∀ x, HasDerivAt (fun t => u (φ t x)) (w x ^ 2) 0

namespace Flow
variable (v : Flow μ f u w)
omit [BorelSpace X] in
theorem time (x : X) : Continuous (fun t => v.φ t x) :=
  v.c.comp (continuous_id.prodMk continuous_const)

omit [BorelSpace X] in
theorem space (t : ℝ) : Continuous (v.φ t) :=
  v.c.comp (continuous_const.prodMk continuous_id)

omit [BorelSpace X] in
theorem density_cont (hf : Continuous f) : Continuous (Function.uncurry (density v.φ f)) := by
  let g : (ℝ × X) → ℝ → ℝ := fun p t => f (v.φ (-t) p.2)
  have h : Continuous (Function.uncurry g) :=
    hf.comp (v.c.comp (continuous_snd.neg.prodMk (continuous_snd.comp continuous_fst)))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0:ℝ)) h continuous_fst).rexp

omit [BorelSpace X] in
theorem one (x : X) : density v.φ f 0 x = 1 := by simp [density]

omit [BorelSpace X] in
theorem deriv (hf : Continuous f) (x : X) (t : ℝ) :
    HasDerivAt (fun r => density v.φ f r x) (density v.φ f t x * f (v.φ (-t) x)) t := by
  have c : Continuous (fun r : ℝ => f (v.φ (-r) x)) := hf.comp ((v.time x).comp continuous_neg)
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).exp

theorem change (hf : Continuous f) (t : ℝ) (p : X → ℝ) (hp : Continuous p) :
    (∫ x, p (v.φ t x) ∂μ) = ∫ x, p x * density v.φ f t x ∂μ := by
  have c : Continuous (density v.φ f t) :=
    show Continuous ((Function.uncurry (density v.φ f)) ∘ (fun x : X => (t,x))) from
      (v.density_cont hf).comp (continuous_const.prodMk continuous_id)
  rw [← integral_map (v.space t).aemeasurable hp.aestronglyMeasurable, v.law,
    integral_withDensity_eq_integral_toReal_smul c.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    have pos : 0 ≤ density v.φ f t x := (Real.exp_pos _).le
    dsimp only
    rw [ENNReal.toReal_ofReal pos,smul_eq_mul,mul_comm])

omit [BorelSpace X] in
theorem uniform [CompactSpace X] (hf : Continuous f) :
    ∃ B : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |density v.φ f t x - 1| ≤ B * t := by
  have h : Continuous (fun p : ℝ × X => density v.φ f p.1 p.2 * f (v.φ (-p.1) p.2)) :=
    (v.density_cont hf).mul (hf.comp (v.c.comp (continuous_fst.neg.prodMk continuous_snd)))
  obtain ⟨B,b⟩ := (isCompact_Icc.prod isCompact_univ :
    IsCompact (Icc (0:ℝ) 1 ×ˢ (univ : Set X))).exists_bound_of_continuousOn h.continuousOn
  refine ⟨B,fun t ht x => ?_⟩
  have l := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (v.deriv hf x s).hasDerivWithinAt)
    (fun s hs => b (s,x) ⟨hs,mem_univ _⟩) (left_mem_Icc.mpr zero_le_one) ht
  simpa only [v.one,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using l

#print axioms uniform
end Flow
end
end Klein.Hexagonal.Poisson
