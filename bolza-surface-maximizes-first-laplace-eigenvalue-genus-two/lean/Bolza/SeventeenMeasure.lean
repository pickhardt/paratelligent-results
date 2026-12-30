import SixteenMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Probability area on a signed Fermi band

Use probability arclength along the core and signed distance divided
by R in the normal direction. The two sides belong to a single band,
with the core counted only once. The Jacobian includes the area
normalization 1/(4π) of the genus-two surface. -/
namespace Bolza.Tube
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

def band (S : Type) : Set (S × ℝ) := univ ×ˢ Icc (-1:ℝ) 1

variable {S : Type} [MeasurableSpace S]

def fermiArea (σ : Measure S) (ℓ : ℝ) : Measure (S × ℝ) :=
  (σ.prod volume).withDensity
    (fun y => ENNReal.ofReal (ℓ * R / (4*Real.pi) * weight y.2))

theorem band_compact (T : Type) [TopologicalSpace T] [CompactSpace T] :
    IsCompact (band T) := isCompact_univ.prod isCompact_Icc

variable [TopologicalSpace S] [CompactSpace S] [BorelSpace S]

theorem area_ne_top (σ : Measure S) [IsProbabilityMeasure σ] (ℓ : ℝ) (_hℓ : 0 < ℓ) :
    fermiArea σ ℓ (band S) ≠ ⊤ := by
  have h : Continuous (fun y : S × ℝ => ℓ * R / (4*Real.pi) * weight y.2) :=
    continuous_const.mul (weight_cont.comp continuous_snd)
  letI : IsLocallyFiniteMeasure (fermiArea σ ℓ) :=
    IsLocallyFiniteMeasure.withDensity_ofReal h
  exact (band_compact S).measure_lt_top.ne

variable [T2Space S] [SecondCountableTopology S]

theorem fermi_integral (σ : Measure S) [IsProbabilityMeasure σ] (ℓ : ℝ) (hℓ : 0 < ℓ)
    (g : S × ℝ → ℝ) (hg : ContinuousOn g (band S)) :
    (∫ y in band S, g y ∂fermiArea σ ℓ) =
      ℓ * R / (4*Real.pi) * ∫ θ, (∫ t in (-1:ℝ)..1, g (θ,t) * weight t) ∂σ := by
  let c := ℓ * R / (4*Real.pi)
  have hc : 0 < c := by unfold c R; positivity
  have h : Continuous (fun y : S × ℝ => c * weight y.2) :=
    continuous_const.mul (weight_cont.comp continuous_snd)
  have he (y : S × ℝ) :
      (ENNReal.ofReal (c * weight y.2)).toReal • g y = c * (g y * weight y.2) := by
    rw [ENNReal.toReal_ofReal (mul_pos hc (weight_pos y.2)).le, smul_eq_mul]
    ring
  have hi : IntegrableOn (fun y => g y * weight y.2) (band S) (σ.prod volume) :=
    (hg.mul (weight_cont.comp continuous_snd).continuousOn).integrableOn_compact (band_compact S)
  rw [fermiArea, setIntegral_withDensity_eq_setIntegral_toReal_smul h.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g (band_compact S).measurableSet]
  simp only [he, integral_const_mul]
  rw [band, setIntegral_prod _ hi, Measure.restrict_univ]
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]
  rfl

#print axioms area_ne_top
#print axioms fermi_integral
end
end Bolza.Tube
