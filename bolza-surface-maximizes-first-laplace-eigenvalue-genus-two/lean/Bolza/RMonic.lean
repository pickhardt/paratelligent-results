import RMetric

/-! # First-kind pairing in the smooth coframe -/
namespace Bolza.Geo.Pole
open PC PC.Bilinear PeriodHodge PeriodSym.Curve GeoProducts MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000
variable {ρ : Point → ℝ} (d : Density ρ)

def linear (y : Weights) (z : ℂ) := y 0 + y 1 * z

theorem combine_value (y : Weights) :
    ∀ᵐ p ∂SheetArea.measure ρ, (d.combine y).val p =
      SheetArea.coeff (Equiv.refl Point) ρ (SheetPair.form (linear y)) p := by
  letI := SheetArea.nonatomic ρ
  filter_upwards [d.combine_ae y,regular_full (SheetArea.measure ρ) (Equiv.refl Point)]
    with p h hr
  change P (abscissa p) ≠ 0 at hr
  have hn : ordinate p ≠ 0 := by
    intro h
    apply hr
    rw [← curve_eq p,h]
    norm_num
  have hne : p ≠ none := by rintro rfl; exact hr (by simp [PeriodSym.Curve.P,abscissa])
  simp only [h,oneForm,rawOmega,if_neg hne,if_neg hn,SheetArea.coeff,Equiv.refl_apply,
    SheetPair.form,linear,Fin.val_zero,Fin.val_one,pow_one,pow_zero]
  ring

theorem pair_value (i : Fin 2) (y : Weights) :
    ⟪(d.combine y).val,d.mode i⟫_ℂ =
      twoSheets (monic i.val) (SheetPair.form (linear y)) := by
  rw [RealL2.metric]
  refine d.sheets.pairing ?_ (d.mode_regular i) (combine_value d y)
  exact (L2.integrable_inner (𝕜 := ℂ) (d.combine y).val (d.mode i)).congr
    (Filter.Eventually.of_forall fun t => RCLike.inner_apply' _ _)

theorem harmonic_cross (a : PeriodFrame) (i : Fin 2) (x y : Weights) :
    Bilinear.cross (rawPeriods a.reference (monic i.val))
        ((a.paths Quintic.base).columns x + bar ((a.paths Quintic.base).columns y)) =
      -2 * Complex.I * ⟪(d.combine y).val,d.mode i⟫_ℂ := by
  let b := a.paths Quintic.base
  have h := a.pairing.of_primitives a.primitives Quintic.base
  have e := a.coords (a.monic_period i)
  rw [← e,pair_value]
  have r (v : Weights) := h _ _ (base_pow i) (Quintic.base.linear_first (v 0) (v 1))
  change Bolza.Geo.cross (b.period (fun z => z^i.val)) (b.period (linear x) + bar (b.period (linear y))) = _
  have hx : Bolza.Geo.cross (b.period (fun z => z^i.val)) (b.period (linear x)) = 0 := (r x).isotropic
  rw [map_add,hx,zero_add]
  refine ((r y true).2).trans ?_
  rw [twoSheets,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [SheetPair.density,SheetPair.mix]
  rw [mul_add]
  rfl

#print axioms harmonic_cross
end
end Bolza.Geo.Pole
