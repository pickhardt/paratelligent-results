import WBochnerTests
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Complex orthogonality on the real weak kernel -/
namespace Bolza.WeakRank
open Lowering MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (d : DiskTests μ)
    {u : Lp ℂ 2 μ} (hu : u ∈ d.toLowering.harmonic)
    (turn : (-I) • u ∈ d.toLowering.harmonic)

include hu turn in
theorem orthogonal (t : d.tests) : ⟪u,d.adjValue t⟫_ℂ = 0 := by
  have h : ⟪u,d.adjValue t⟫_ℝ = 0 := by
    simpa only [inner_zero_left] using (d.toLowering.harmonic_iff _).mp hu t
  have k : ⟪(-I) • u,d.adjValue t⟫_ℝ = 0 := by
    simpa only [inner_zero_left] using (d.toLowering.harmonic_iff _).mp turn t
  have res (x y : Lp ℂ 2 μ) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
    rw [L2.inner_def,L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜:=ℂ) x y)
  rw [res] at h k
  rw [inner_smul_left] at k
  change (conj (-I) * ⟪u,d.adjValue t⟫_ℂ).re = 0 at k
  simp only [map_neg,conj_I,neg_neg,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,neg_eq_zero] at k
  exact Complex.ext h k

include hu turn in
theorem test_zero (t : d.tests) :
    Integrable (fun y => raised (d.chart t y) * conj (u y)) μ ∧
      (∫ y, raised (d.chart t y) * conj (u y) ∂μ) = 0 := by
  have a : (fun y => ⟪u y, d.adjValue t y⟫_ℂ) =ᵐ[μ]
      fun y => raised (d.chart t y) * conj (u y) := by
    filter_upwards [d.adjValue_ae t] with y hy
    rw [RCLike.inner_apply,hy]
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) u (d.adjValue t)).congr a,?_⟩
  rw [← integral_congr_ae a,← L2.inner_def]
  exact orthogonal d hu turn t

#print axioms test_zero
end
end Bolza.WeakRank
