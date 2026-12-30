import RExact

/-! # A first-kind differential has no exact part

Orthogonality separates the two summands of the antiholomorphic
component. Stokes then equates the energies of the two derivatives
of a global primitive.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge PeriodSym.Curve GeoProducts MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14500
variable {ρ : Point → ℝ} {d : Density ρ}

private theorem exact_stokes (u : Energy d) (w : functions) (y : Weights)
    (h : (d.combine y).val + del ρ u.finite (functions.conjugation w) = 0) :
    del ρ u.finite w = 0 := by
  have orth := d.orthogonal _ u.hodge.orthogonal _ (d.combine y).property
    (functions.conjugation w)
  rw [eq_neg_of_add_eq_zero_left h,inner_neg_left,neg_eq_zero] at orth
  have e := u.hodge.stokes w (functions.conjugation w)
  rw [functions.involutive w,orth] at e
  exact inner_self_eq_zero.mp e

private theorem del_zero (u : Energy d) (f : Diff) (w : functions) (x y : Weights)
    (hw : ∀ p : Point, P (abscissa p) ≠ 0 → ∀ v : ℂ,
      v * f (abscissa p) (ordinate p) - harmonicForm (fun _ => 1) x y p v = LocalX.D p w v) :
    del ρ u.finite w = 0 := by
  let α : TangentForm := fun p v => v * f (abscissa p) (ordinate p)
  have hz (p : Point) : Pole.anti α p = 0 := by
    unfold Pole.anti α
    rw [← mul_assoc,Complex.I_mul_I]
    simp
  apply exact_stokes u w y
  apply Lp.ext
  filter_upwards [Pole.coeff_combine α x y w hw u,RealL2.zero (μ := SheetArea.measure ρ)]
    with r e h
  rw [e,h,SheetArea.coeff,Pole.asCoeff,hz,map_zero,zero_div]

private theorem read_first {a x y : ℂ}
    (h : (1 * a - (x * 1 + conj (y * 1))) -
      Complex.I * (Complex.I * a - (x * Complex.I + conj (y * Complex.I))) = 0) :
    a = x := by
  simp only [one_mul,mul_one,map_mul,Complex.conj_I] at h
  ring_nf at h
  rw [Complex.I_sq] at h
  linear_combination h / 2

theorem first_ae (u : Energy d) (f : Diff) (w : functions) (x y : Weights)
    (hw : ∀ p : Point, P (abscissa p) ≠ 0 → ∀ v : ℂ,
      v * f (abscissa p) (ordinate p) = expandForm (fun _ => 1) w x y p v) :
    ∀ᵐ p ∂SheetArea.measure ρ,
      f (abscissa p) (ordinate p) = (x 0 + x 1 * abscissa p) / ordinate p := by
  have he (p : Point) (hp : P (abscissa p) ≠ 0) (v : ℂ) :
      v * f (abscissa p) (ordinate p) - harmonicForm (fun _ => 1) x y p v = LocalX.D p w v := by
    rw [hw p hp,expandForm,harmonicForm,dw,Real.sqrt_one,Complex.ofReal_one,div_one,map_mul]
    ring
  have h := del_regular ρ u.finite w
  rw [del_zero u f w x y he] at h
  letI := SheetArea.nonatomic ρ
  filter_upwards [h,RealL2.zero (μ := SheetArea.measure ρ),
    regular_full (SheetArea.measure ρ) (Equiv.refl Point)] with p ep zp hp
  change P (abscissa p) ≠ 0 at hp
  have nz : (Real.sqrt (ρ p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (d.positive p)).ne'
  rw [zp,eq_comm,div_eq_zero_iff,or_iff_left nz,div_eq_zero_iff,
    or_iff_left (by norm_num : (2 : ℂ) ≠ 0),← he p hp,← he p hp] at ep
  have e : f (abscissa p) (ordinate p) = oneForm (fun _ => 1) x p :=
    read_first (y := oneForm (fun _ => 1) y p) ep
  rw [e,oneForm,rawOmega_regular _ _ p hp,rawOmega_regular _ _ p hp]
  norm_num
  ring

#print axioms first_ae
end
end Bolza.Geo
