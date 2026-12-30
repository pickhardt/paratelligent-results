import FrameLift

/-! Real scalings commute with every real-linear endomorphism. Thus
the coframe matrix of the endomorphism is independent of the density
used to normalize the chosen tangent vector. -/
namespace Bolza.Geo
open PeriodSym.Curve ChartFrame
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 1300000

theorem endomorphism_div (a c : Point → ℂ) (p : Point) (v : ℂ) (r : ℝ) :
    endomorphism a c p (v / (r : ℂ)) = endomorphism a c p v / (r : ℂ) := by
  rw [endomorphism,endomorphism,map_div₀,Complex.conj_ofReal,add_div,
    mul_div_assoc,mul_div_assoc]

private theorem scaled_matrix (a c : Point → ℂ) (p : Point) (w v : ℂ)
    (r : ℝ) (hr : (r : ℂ) ≠ 0) :
    (w * (r : ℂ)) * endomorphism a c p (v / (w * (r : ℂ))) =
      w * endomorphism a c p (v / w) := by
  rw [div_mul_eq_div_div,endomorphism_div,mul_assoc,mul_div_cancel₀ _ hr]

theorem ChartFrame.unnormalized {ρ : Point → ℝ} (d : Density ρ) (g : CurveGerm) (z : ℂ) :
    value (fun _ => 1) g z = value ρ g z * (Real.sqrt (ρ (g.point z)) : ℂ) := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (d.positive (g.point z))).ne'
  simp only [value,rawOmega,Real.sqrt_one,Complex.ofReal_one,div_one,div_mul_cancel₀ _ hn]

theorem ChartTensor.coordinate {ρ : Point → ℝ} {c : Point → ℂ} (h : ChartTensor ρ c)
    (d : Density ρ) {a : Point → ℂ} (ha : a ∈ functions) (g : CurveGerm) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun z => value (fun _ => 1) g z *
      endomorphism a c (g.point z) (v / value (fun _ => 1) g z)) g.t := by
  apply (h.smooth d ha g v).congr_of_eventuallyEq
  filter_upwards with z
  rw [unnormalized d g z]
  exact scaled_matrix _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (d.positive (g.point z))).ne')

#print axioms ChartTensor.coordinate
end
end Bolza.Geo
