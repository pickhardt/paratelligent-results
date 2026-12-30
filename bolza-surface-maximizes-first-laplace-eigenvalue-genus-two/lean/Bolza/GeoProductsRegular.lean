import GeoProductsUniform
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! Each finite branch fiber is a singleton. Together with infinity
these exceptional fibers have area zero for every nonatomic measure. -/
namespace Bolza.GeoProducts
open MeasureTheory PeriodSym.Curve
open Complex (I)
noncomputable section
set_option maxHeartbeats 650000
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [NoAtoms μ] (mark : X ≃ Point)

private theorem avoids (q : Point) : ∀ᵐ x ∂μ, mark x ≠ q := by
  rw [ae_iff]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  exact mark.injective ((not_not.mp hx).trans (not_not.mp hy).symm)

private theorem avoids_root (z : ℂ) :
    ∀ᵐ x ∂μ, ∀ p : Affine, mark x = some p → P p.x = 0 → p.x ≠ z := by
  by_cases h : P z = 0
  · let r : Affine := ⟨z,0,by rw [h]; norm_num⟩
    filter_upwards [avoids μ mark (some r)] with x hx
    intro p e hp eq
    have k : p.y = 0 := sq_eq_zero_iff.mp (p.equation.trans hp)
    have a : p = r := Affine.ext eq k
    exact hx (e.trans (congrArg some a))
  · filter_upwards with x
    intro p _ hp eq
    exact h (eq ▸ hp)

theorem regular_full : ∀ᵐ x ∂μ, P (abscissa (mark x)) ≠ 0 := by
  filter_upwards [avoids μ mark none,avoids_root μ mark 0,avoids_root μ mark 1,
    avoids_root μ mark (-1),avoids_root μ mark I,avoids_root μ mark (-I)]
    with x inf a b c d e
  cases h : mark x with
  | none => exact (inf h).elim
  | some p =>
    change P p.x ≠ 0
    intro hp
    have f : (p.x-I)*(p.x+I) = p.x^2+1 := by
      rw [mul_comm,← sq_sub_sq,Complex.I_sq]
      ring
    have r : p.x*(p.x-1)*(p.x+1)*((p.x-I)*(p.x+I)) = 0 := by
      rw [f,← hp,P]
      ring
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (a p h hp) (sub_ne_zero.mpr (b p h hp)))
      (by intro u; exact c p h hp (eq_neg_of_add_eq_zero_left u)))
      (mul_ne_zero (sub_ne_zero.mpr (d p h hp))
        (by intro u; exact e p h hp (eq_neg_of_add_eq_zero_left u))) r

#print axioms regular_full
end
end Bolza.GeoProducts
