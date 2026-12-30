import FDensity
import FSlope
import CSFinite
import SysRayleigh

/-! # Variational comparison from the distribution of a single Lipschitz coordinate -/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Klein.Sys
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [IsFiniteMeasure (μH[2] : Measure X)]

theorem integralRayleigh {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (mp : 0 < (μH[2] : Measure X).real univ)
    (lip : ∀ a : ℝ, ∃ k : ℝ≥0, LipschitzWith k (fun x => f x - a))
    (bound : ∀ a : ℝ, ∀ x, slope (fun y => f y - a) x ≤ ‖g x‖ / R) :
    first X * R^2 * ((∫ x, f x ^ 2 ∂μH[2]) * (μH[2] : Measure X).real univ -
      (∫ x, f x ∂μH[2])^2) ≤ (∫ x, g x ^ 2 ∂μH[2]) * (μH[2] : Measure X).real univ := by
  let μ := (μH[2] : Measure X)
  let M := μ.real univ
  let P := ∫ x, f x ∂μ
  let a := P / M
  let v := fun x => f x - a
  obtain ⟨k,hk⟩ := lip a
  have hf : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2 : Integrable (fun x => f x ^ 2) μ :=
    (cf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2 : Integrable (fun x => g x ^ 2) μ :=
    (cg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ma : M*a = P := mul_div_cancel₀ P mp.ne'
  have mean : ∫ x, v x ∂μ = 0 := by
    unfold v
    rw [integral_sub hf (integrable_const _),integral_const,smul_eq_mul]
    exact sub_eq_zero.mpr ma.symm
  have variance : (∫ x, v x ^ 2 ∂μ) * M = (∫ x, f x ^ 2 ∂μ) * M - P^2 := by
    have e : (fun x => v x ^ 2) = (fun x => f x ^ 2 - (2*a) * f x + a^2) := by
      ext x
      dsimp [v]
      ring
    have hi : Integrable (fun x => f x ^ 2 - (2*a)*f x) μ := hf2.sub (hf.const_mul _)
    rw [e,integral_add hi (integrable_const _),
      integral_sub hf2 (hf.const_mul _),integral_const_mul,integral_const,smul_eq_mul]
    change ((∫ x, f x ^ 2 ∂μ) - 2*a*P + M*a^2)*M = _
    rw [←ma]
    ring
  have test : first X * (∫ x, v x ^ 2 ∂μ) ≤ ∫ x, slope v x ^ 2 ∂μ := by
    rcases (integral_nonneg (μ := μ) (f := fun x => v x ^ 2)
      (fun x => sq_nonneg _)).eq_or_lt with eq|pos
    · rw [←eq,mul_zero]
      exact integral_nonneg fun _ => sq_nonneg _
    · exact (le_div_iff₀ pos).mp (of_mean_zero hk mean pos).upper
  have energy : (∫ x, slope v x ^ 2 ∂μ) ≤ (∫ x, g x ^ 2 ∂μ) / R^2 := by
    rw [←integral_div]
    apply integral_mono (energy_integrable hk) (hg2.div_const _)
    intro x
    simpa only [div_pow,Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (slope_nonneg v x) (bound a x) 2
  have u := (le_div_iff₀ (sq_pos_of_pos radius_pos)).mp (test.trans energy)
  change first X * R^2 * ((∫ x, f x ^ 2 ∂μ) * M - P^2) ≤ (∫ x, g x ^ 2 ∂μ) * M
  rw [←variance]
  convert mul_le_mul_of_nonneg_right u mp.le using 1
  ring

namespace Profile
variable {ρ : X → ℝ} {K : ℝ} (h : Profile (μH[2] : Measure X) ρ K)
include h
theorem neumann : Neumann (first X) := by
  intro f g df cg
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have mp : 0 < (μH[2] : Measure X).real univ := h.total.symm ▸ mul_pos h.pos sinh_pos_R
  have u := integralRayleigh (cf.comp h.q_lip.continuous) (cg.comp h.q_lip.continuous)
    mp (h.test_lip df cg) (h.chain_bound df cg)
  have m := h.integrate (continuous_const (y := (1 : ℝ)))
  rw [integral_const,smul_eq_mul,mul_one] at m
  have fm := h.integrate (cf.pow 2)
  have gm := h.integrate (cg.pow 2)
  simp only [Function.comp_apply,Pi.pow_apply] at u fm gm
  rw [fm,gm,h.integrate cf,m] at u
  unfold weighted
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos h.pos radius_pos))
  linarith only [u]

theorem bound : first X < 2.677930 := Klein.Sys.rayleigh h.neumann
#print axioms bound
end Profile
end
end Klein.Hexagonal.Tubes
