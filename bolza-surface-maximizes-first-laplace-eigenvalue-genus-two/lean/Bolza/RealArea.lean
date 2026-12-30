import RealAreaMeasure
import RealL2Base

/-! In the measured unit frame the coefficient of f dx is f/√ρ.
The Hermitian density cancels the area factor on each sheet. This
computes the ordinary L² pairing of the actual Lp representatives. -/
namespace Bolza.Geo.SheetArea
open MeasureTheory PeriodSym.Curve GeoProducts PC
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

variable {T : Type} [MeasurableSpace T] {μ : Measure T}
    {mark : T ≃ Point} {ρ : T → ℝ} (a : SheetArea μ mark ρ)

/-- Unit-frame expression of an affine differential. -/
def coeff (mark : T ≃ Point) (ρ : T → ℝ) (f : Bilinear.Diff) (t : T) : ℂ :=
  f (abscissa (mark t)) (ordinate (mark t)) / Real.sqrt (ρ t)

private theorem cancel (u v : ℂ) {r : ℝ} (h : 0 < r) :
    (ENNReal.ofReal r).toReal •
      (conj (v / (Real.sqrt r : ℂ)) * (u / (Real.sqrt r : ℂ))) = u * conj v := by
  have nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [ENNReal.toReal_ofReal h.le,Complex.real_smul,map_div₀,Complex.conj_ofReal,
    div_mul_div_comm,← sq,← Complex.ofReal_pow,Real.sq_sqrt h.le,
    mul_div_cancel₀ _ nz,mul_comm]

include a

theorem on_sheet (b : Bool) {F G : T → ℂ} {f g : Bilinear.Diff}
    (hf : ∀ᵐ t ∂μ, F t = coeff mark ρ f t)
    (hg : ∀ᵐ t ∂μ, G t = coeff mark ρ g t) :
    ∀ᵐ z : ℂ, weighted mark ρ b (fun t => conj (G t) * F t) z =
      f z (y b z) * conj (g z (y b z)) := by
  filter_upwards [a.pull hf b,a.pull hg b,a.pos b] with z he hd hp
  dsimp only [weighted,weight]
  rw [he,hd,coeff,coeff,x_eq,y_eq,cancel _ _ hp]

theorem pairing {F G : T → ℂ} {f g : Bilinear.Diff}
    (hi : Integrable (fun t => conj (G t) * F t) μ)
    (hf : ∀ᵐ t ∂μ, F t = coeff mark ρ f t)
    (hg : ∀ᵐ t ∂μ, G t = coeff mark ρ g t) :
    (∫ t, conj (G t) * F t ∂μ) = twoSheets f g := by
  rw [a.integral _ hi,twoSheets]
  apply integral_congr_ae
  filter_upwards [a.on_sheet true hf hg,a.on_sheet false hf hg] with z e d
  exact congrArg₂ (· + ·) e d

theorem pair_of_metric {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (one : U → T → ℂ)
    (metric : ∀ u v : U, ⟪u,v⟫_ℂ = ∫ t, conj (one u t) * one v t ∂μ)
    (integrable : ∀ u v, Integrable (fun t => conj (one u t) * one v t) μ)
    (differential : Bilinear.Diff → U)
    (value : ∀ f, Bilinear.Holomorphic f → ∀ᵐ t ∂μ, one (differential f) t =
      f (abscissa (mark t)) (ordinate (mark t)) / Real.sqrt (ρ t))
    (f g : Bilinear.Diff) (hf : Bilinear.Holomorphic f) (hg : Bilinear.Holomorphic g) :
    ⟪differential g,differential f⟫_ℂ = twoSheets f g :=
  (metric _ _).trans (a.pairing (integrable _ _) (value f hf) (value g hg))

/-- Direct replacement for the area field of Geo.Central. -/
theorem pair (differential : Bilinear.Diff → RealL2.U μ)
    (value : ∀ f, Bilinear.Holomorphic f → ∀ᵐ t ∂μ, differential f t =
      f (abscissa (mark t)) (ordinate (mark t)) / Real.sqrt (ρ t))
    (f g : Bilinear.Diff) (hf : Bilinear.Holomorphic f) (hg : Bilinear.Holomorphic g) :
    ⟪differential g,differential f⟫_ℂ = twoSheets f g := by
  apply a.pair_of_metric (fun u : RealL2.U μ => fun t => u t) RealL2.metric _ differential
    value f g hf hg
  intro u v
  exact (L2.integrable_inner (𝕜 := ℂ) u v).congr
    (Filter.Eventually.of_forall fun t => RCLike.inner_apply' _ _)

#print axioms pair_of_metric
#print axioms pair
end
end Bolza.Geo.SheetArea
