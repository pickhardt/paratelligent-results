import RSheet
import RealDerivativePair

/-! # Read a wedge integral in the measured coframe

The factor -2i comes from dx ∧ d̄x. The two unit coframes contribute
the reciprocal of the density, which cancels the area weight.
-/
namespace Bolza.Geo.Pole
open PC PC.Bilinear PeriodHodge PeriodSym.Curve GeoProducts Quintic MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000

variable {ρ : Point → ℝ} (d : Density ρ)

def asCoeff (α : TangentForm) (x y : ℂ) : ℂ :=
  conj (anti α (basePoint (base.aff (x,y))))

theorem metric_read (i : Fin 2) (α : TangentForm) (u : Forms ρ)
    (hu : ∀ᵐ r ∂SheetArea.measure ρ,
      u r = SheetArea.coeff (Equiv.refl Point) ρ (asCoeff α) r) :
    sheetInt (integrand i α) ∧ total (integrand i α) = -2 * Complex.I * ⟪u,d.mode i⟫_ℂ := by
  let F := fun r => conj (u r) * d.mode i r
  have intF : Integrable F (SheetArea.measure ρ) :=
    (L2.integrable_inner (𝕜 := ℂ) u (d.mode i)).congr
      (Filter.Eventually.of_forall fun t => RCLike.inner_apply' _ _)
  have on (b : Bool) : Integrable F (SheetArea.part (Equiv.refl Point) ρ b) := by
    have h := intF
    rw [d.sheets.decompose,integrable_add_measure] at h
    cases b
    · exact h.2
    · exact h.1
  have eq (b : Bool) :
      (fun x => integrand i α x (SheetArea.y b x)) =ᵐ[volume]
        fun x => -2 * Complex.I * SheetArea.weighted (Equiv.refl Point) ρ b F x := by
    have e := d.sheets.on_sheet b (f:=monic i.val) (g:=asCoeff α)
      (F:=fun r => d.mode i r) (G:=fun r => u r) (d.mode_regular i) hu
    filter_upwards [e] with z hz
    dsimp only [F]
    rw [hz,integrand,asCoeff,starRingEnd_self_apply,mul_assoc]
  have part (b : Bool) := d.sheets.on_part b F (on b)
  refine ⟨fun b => ((part b).1.const_mul _).congr (eq b).symm,?_⟩
  rw [total,integral_congr_ae (eq true),integral_congr_ae (eq false),
    integral_const_mul,integral_const_mul,← (part true).2,← (part false).2,
    ← mul_add,← integral_add_measure (on true) (on false),← d.sheets.decompose, RealL2.metric]

#print axioms metric_read
end
end Bolza.Geo.Pole
