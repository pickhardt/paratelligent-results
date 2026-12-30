import RealEnergy

/-! # Recovering a one-form from its two quadratic products

Write ω₀ for dx/y and ω₁ for x dx/y in the measured coframe.
If fωᵢ = Pᵢ(x)ω₀² with Pᵢ quadratic, then xP₀=P₁ almost
everywhere on a sheet. This forces the leading coefficient of P₀
to vanish. Division off the branch locus recovers f in the monic span.
-/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts SheetArea
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

namespace ProductMetric
variable {ρ : Point → ℝ}

private theorem linear_coeff {u v : Fin 3 → ℂ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), z * poly u z = poly v z) : u 2 = 0 := by
  have e := ((show Continuous (fun z => z * poly u z) by unfold poly; fun_prop).ae_eq_iff_eq
    volume (show Continuous (poly v) by unfold poly; fun_prop)).mp h
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have hn := congrFun e (-1)
  have h2 := congrFun e 2
  unfold poly at h0 h1 hn h2
  linear_combination h2/6 - h1/2 + h0/2 - hn/6

theorem abscissa_mul (p : Point) (hp : P (abscissa p) ≠ 0) :
    rawOmega ρ 1 p = abscissa p * rawOmega ρ 0 p := by
  rw [rawOmega_regular ρ 1 p hp,rawOmega_regular ρ 0 p hp]
  norm_num
  ring

theorem divide_products (a : ProductMetric ρ) (f : Point → ℂ) (q r : a.Q)
    (e : ∀ᵐ p ∂measure ρ, f p * rawOmega ρ 0 p = a.value p q)
    (h : ∀ᵐ p ∂measure ρ, f p * rawOmega ρ 1 p = a.value p r) :
    ∃ A B : ℂ, ∀ᵐ p ∂measure ρ, f p = A * rawOmega ρ 0 p + B * rawOmega ρ 1 p := by
  let u := a.basis.symm q
  let v := a.basis.symm r
  have u0 : u 2 = 0 := by
    apply linear_coeff (v:=v)
    have pu := (canonical ρ a.meas a.positive).pull e true
    have pv := (canonical ρ a.meas a.positive).pull h true
    filter_upwards [pu,pv,regular_plane] with z hu hv hz
    let p := sectionAt (Equiv.refl Point) true z
    have hp : P (abscissa p) ≠ 0 := hz
    change f p * rawOmega ρ 0 p = evaluate ρ p u at hu
    change f p * rawOmega ρ 1 p = evaluate ρ p v at hv
    rw [affine ρ u p hp] at hu
    rw [abscissa_mul p hp,affine ρ v p hp] at hv
    apply mul_right_cancel₀ (pow_ne_zero 2 (a.omega_ne p hp))
    change abscissa p * poly u (abscissa p) * _ = poly v (abscissa p) * _
    rw [mul_assoc,← hu,← hv]
    ring
  refine ⟨u 0,u 1,?_⟩
  letI := nonatomic ρ
  filter_upwards [e,regular_full (measure ρ) (Equiv.refl Point)] with p hp reg
  change f p * rawOmega ρ 0 p = evaluate ρ p u at hp
  apply mul_right_cancel₀ (a.omega_ne p reg)
  rw [hp,affine ρ u p reg,abscissa_mul p reg,poly,u0]
  ring
end ProductMetric

theorem Density.in_span {ρ : Point → ℝ} (d : Density ρ) (f : Forms ρ)
    (products : ∀ i : Fin 2, ∃ q : d.product.Q,
      ∀ᵐ p ∂measure ρ, f p * rawOmega ρ i p = d.product.value p q) : f ∈ d.space := by
  obtain ⟨q,hq⟩ := products 0
  obtain ⟨r,hr⟩ := products 1
  obtain ⟨A,B,h⟩ := d.product.divide_products f q r hq hr
  have e : f = A • d.mode 0 + B • d.mode 1 := by
    apply Lp.ext
    filter_upwards [h,d.mode_ae 0,d.mode_ae 1,Lp.coeFn_smul A (d.mode 0),
      Lp.coeFn_smul B (d.mode 1),Lp.coeFn_add (A • d.mode 0) (B • d.mode 1)]
      with p hp a b ha hb hab
    simp only [hab,Pi.add_apply,ha,hb,Pi.smul_apply,smul_eq_mul,a,b,hp]
  rw [e]
  exact d.space.add_mem (d.space.smul_mem A (d.mode_mem 0)) (d.space.smul_mem B (d.mode_mem 1))

#print axioms ProductMetric.divide_products
#print axioms Density.in_span
end
end Bolza.Geo
