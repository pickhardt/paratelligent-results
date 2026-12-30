import RMetric

/-! # Exact corrections vanish against holomorphic forms
The conjugate of the antiholomorphic part of a differential dw is the
holomorphic part of the differential of the conjugate function.
-/
namespace Bolza.Geo.Pole
open PC PC.Bilinear PeriodHodge PeriodSym.Curve GeoProducts Quintic MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 19000
variable {ρ : Point → ℝ} {d : Density ρ}

theorem back_point (p : Point) (hp : P (abscissa p) ≠ 0) :
    basePoint (base.aff (abscissa p, ordinate p)) = p := by
  cases p with
  | none => exact (hp (by simp [PeriodSym.Curve.P,abscissa])).elim
  | some r => exact basePoint_aff _ (curve_eq (some r))

theorem mode_scale (y : Weights) (p : Point) (hp : P (abscissa p) ≠ 0) :
    oneForm ρ y p = oneForm (fun _ => 1) y p / Real.sqrt (ρ p) := by
  have hn : ordinate p ≠ 0 := by
    intro h
    apply hp
    rw [← curve_eq p,h]
    norm_num
  have h : p ≠ none := by rintro rfl; exact hp (by simp [PeriodSym.Curve.P,abscissa])
  simp only [oneForm,rawOmega,if_neg h,if_neg hn,Real.sqrt_one,Complex.ofReal_one,div_one]
  ring

theorem coeff_combine (α : TangentForm) (x y : Weights) (w : functions)
    (hw : ∀ p : Point, P (abscissa p) ≠ 0 → ∀ v,
      α p v - harmonicForm (fun _ => 1) x y p v = LocalX.D p w v)
    (u : Energy d) :
    ∀ᵐ p ∂SheetArea.measure ρ,
      ((d.combine y).val + del ρ u.finite (functions.conjugation w)) p =
        SheetArea.coeff (Equiv.refl Point) ρ (asCoeff α) p := by
  letI := SheetArea.nonatomic ρ
  filter_upwards [Lp.coeFn_add (d.combine y).val (del ρ u.finite (functions.conjugation w)),
    d.combine_ae y,del_regular ρ u.finite (functions.conjugation w),
    regular_full (SheetArea.measure ρ) (Equiv.refl Point)] with p add h j r
  change P (abscissa p) ≠ 0 at r
  rw [add,Pi.add_apply,h,j,LocalX.D_conj p r,LocalX.D_conj p r,
    ← hw p r,← hw p r,mode_scale y p r]
  simp only [SheetArea.coeff,Equiv.refl_apply,asCoeff,back_point p r,anti,
    harmonicForm,map_add,map_sub,map_mul,map_one,starRingEnd_self_apply,
    Complex.conj_I,map_neg,neg_neg,map_div₀,map_ofNat,mul_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem exact_correction (α : TangentForm) (x y : Weights) (w : functions)
    (hw : ∀ p : Point, P (abscissa p) ≠ 0 → ∀ v,
      α p v - harmonicForm (fun _ => 1) x y p v = LocalX.D p w v)
    (u : Energy d) (i : Fin 2) :
    sheetInt (integrand i α) ∧
    total (integrand i α) = -2 * Complex.I * ⟪(d.combine y).val,d.mode i⟫_ℂ := by
  have k := metric_read d i α _ (coeff_combine α x y w hw u)
  have z := u.hodge.orthogonal i (functions.conjugation w)
  rw [inner_add_left,← inner_conj_symm (del ρ u.finite (functions.conjugation w)) (d.mode i),z,map_zero,add_zero] at k
  exact k

#print axioms exact_correction
end
end Bolza.Geo.Pole
