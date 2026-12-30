import GeoMetricBundle

/-! Choose the coordinate x at unramified finite points, y at the
finite branch points, and v = y/x³ at infinity. With s = 1/x the
reciprocal equation is v² = s − s⁵. In the last two coordinates the
derivatives are given by P'(x) dx = 2y dy and (1−5s⁴) ds = 2v dv.
The two monic differentials are −s ds/v and −ds/v near infinity. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section

open Classical in
def rawOmega (ρ : Point → ℝ) (i : Fin 2) (p : Point) : ℂ :=
  (if p = none then (if i = 0 then 0 else -2)
   else if ordinate p = 0 then abscissa p ^ i.val * 2 / (5 * abscissa p ^ 4 - 1)
   else abscissa p ^ i.val / ordinate p) / Real.sqrt (ρ p)

theorem rawOmega_regular (ρ : Point → ℝ) (i : Fin 2) (p : Point) (hp : P (abscissa p) ≠ 0) :
    rawOmega ρ i p = abscissa p ^ i.val / ordinate p / Real.sqrt (ρ p) := by
  have h₁ : p ≠ none := by rintro rfl; simp [abscissa,P] at hp
  have h₂ : ordinate p ≠ 0 := by
    intro e
    apply hp
    rw [← curve_eq,e,zero_pow (by decide : 2 ≠ 0)]
  rw [rawOmega,if_neg h₁,if_neg h₂]

theorem rawOmega_branch (ρ : Point → ℝ) (i : Fin 2) (p : Affine) (hp : p.y = 0) :
    rawOmega ρ i (some p) = p.x^i.val * 2 / (5*p.x^4-1) / Real.sqrt (ρ (some p)) ∧
    5*p.x^4-1 ≠ 0 := by
  constructor
  · simp [rawOmega,ordinate,abscissa,hp]
  · exact (Coordinates.nonsingular (Coordinates.base p)).resolve_left (by simp [hp])

theorem rawOmega_infinity (ρ : Point → ℝ) :
    rawOmega ρ 0 none = 0 ∧ rawOmega ρ 1 none = -2 / (Real.sqrt (ρ none) : ℂ) := by
  simp [rawOmega]

theorem rawOmega_measurable [MeasurableSpace Point] (ρ : Point → ℝ)
    (mx : Measurable abscissa) (my : Measurable ordinate) (mρ : Measurable ρ)
    (mi : MeasurableSet ({none} : Set Point)) (i : Fin 2) :
    Measurable (rawOmega ρ i) := by
  unfold rawOmega
  apply Measurable.div
  · refine Measurable.ite mi measurable_const ?_
    exact Measurable.ite (my (measurableSet_singleton 0))
      (((mx.pow_const _).mul_const _).div ((measurable_const.mul (mx.pow_const _)).sub_const _))
      ((mx.pow_const _).div my)
  · exact Complex.continuous_ofReal.measurable.comp mρ.sqrt

#print axioms rawOmega_regular
#print axioms rawOmega_branch
#print axioms rawOmega_measurable
end
end Bolza.Geo
