import IGreenSpectral
import NineteenMeasure

/-! # Real Parseval on probability area

The spectral basis uses area of mass 4π. Inserting each test function
divided by √(4π) preserves its inner products and converts the constant
mode to the ordinary mean. Completeness then gives the centered pairing
as an unconditional sum over all nonconstant modes. -/
namespace Bolza.Quasi.Surface.SpectralData
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

theorem mode_mem {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X} (b : SpectralData (area ν) p) (i : ℕ) :
    MemLp (fun x => Real.sqrt (4*Real.pi) * b.φ i x) 2 ν := by
  have h : MemLp (b.φ i) 2 (area ν) := (Lp.memLp (b.b.fn (i+1))).ae_eq (b.version i)
  have pos : ENNReal.ofReal (4*Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have k : MemLp (b.φ i) 2 ((ENNReal.ofReal (4*Real.pi))⁻¹ • area ν) := h.smul_measure (ENNReal.inv_ne_top.mpr pos)
  have eq : (ENNReal.ofReal (4*Real.pi))⁻¹ • area ν = ν := by
    rw [area,smul_smul,ENNReal.inv_mul_cancel pos ENNReal.ofReal_ne_top,one_smul]
  rw [eq] at k
  exact k.const_mul _

private theorem normalized {X : Type} [MeasurableSpace X] {ν : Measure X} {u v : Lp ℝ 2 (area ν)} {f g : X → ℝ}
    (hu : (u : X → ℝ) =ᵐ[area ν] fun x => (Real.sqrt (4*Real.pi))⁻¹ * f x)
    (hv : (v : X → ℝ) =ᵐ[area ν] g) :
    ⟪u,v⟫_ℝ = ∫ x, f x * (Real.sqrt (4*Real.pi) * g x) ∂ν := by
  rw [Integration.pairing hu hv,Integration.scale (μ := area ν) (ν := ν) rfl,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h : Real.sqrt (4*Real.pi) ≠ 0 := by positivity
  have e : Real.sqrt (4*Real.pi)^2 = 4*Real.pi := Real.sq_sqrt (by positivity)
  calc
    _ = Real.sqrt (4*Real.pi)^2 * ((Real.sqrt (4*Real.pi))⁻¹ * f x * g x) := by rw [e]
    _ = _ := by field_simp; ring

theorem real_parseval {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X} (b : SpectralData (area ν) p)
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    HasSum (fun i => (∫ x, f x * (Real.sqrt (4*Real.pi) * b.φ i x) ∂ν) *
      (∫ x, g x * (Real.sqrt (4*Real.pi) * b.φ i x) ∂ν))
      ((∫ x, f x * g x ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)) := by
  let r := Real.sqrt (4*Real.pi)
  have hr : Real.sqrt (4*Real.pi) ≠ 0 := by positivity
  have h₁ : MemLp (fun x => r⁻¹ * f x) 2 (area ν) :=
    (hf.const_mul _).smul_measure ENNReal.ofReal_ne_top
  have h₂ : MemLp (fun x => r⁻¹ * g x) 2 (area ν) :=
    (hg.const_mul _).smul_measure ENNReal.ofReal_ne_top
  let u := h₁.toLp _
  let v := h₂.toLp _
  have total : HasSum (fun i => ⟪u,b.b.fn i⟫_ℝ * ⟪v,b.b.fn i⟫_ℝ) ⟪u,v⟫_ℝ := by
    have q := (b.b.complete v).mapL (innerSL ℝ u)
    convert q using 1
    · funext i
      rw [innerSL_apply,real_inner_smul_right,
        real_inner_comm (b.b.fn i) v,mul_comm]
  have h := (hasSum_nat_add_iff' 1).mpr total
  have hu : (u : X → ℝ) =ᵐ[area ν] fun x => (Real.sqrt (4*Real.pi))⁻¹ * f x := h₁.coeFn_toLp
  have hv : (v : X → ℝ) =ᵐ[area ν] fun x => (Real.sqrt (4*Real.pi))⁻¹ * g x := h₂.coeFn_toLp
  rw [Finset.sum_range_one, normalized hu hv, normalized hu b.constant,
    normalized hv b.constant] at h
  simp only [← mul_assoc,mul_inv_cancel_right₀ hr,mul_inv_cancel₀ hr,mul_one] at h
  apply h.congr_fun
  intro i
  rw [normalized hu (b.version i),normalized hv (b.version i)]

#print axioms mode_mem
#print axioms real_parseval
end
end Bolza.Quasi.Surface.SpectralData
