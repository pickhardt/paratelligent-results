import EighteenDensity

namespace Bolza.Deformation.Metric
open Real MeasureTheory
variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {t : ℝ} (d : Metric μ ν t)

theorem transfer (ht : 0 < t) (hT : t ≤ 0.04) {f : X → ℝ} (j : Integrable f ν) :
    Integrable (fun x => jac (d.bel x) (d.u x)*f x) μ ∧
    (∫ x, jac (d.bel x) (d.u x)*f x ∂μ) = 4*π * (∫ x, f x ∂ν) := by
  have h : 0 ≤ margin t := by
    unfold margin
    linarith only [pow_le_pow_left₀ ht.le hT 2]
  let a := fun x => ENNReal.ofReal (jac (d.bel x) (d.u x))
  have m : Measurable a := d.meas.ennreal_ofReal
  have fin : ∀ᵐ x ∂μ, a x < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have cv (x : X) : (a x).toReal = jac (d.bel x) (d.u x) :=
    ENNReal.toReal_ofReal (h.trans (d.density ht hT x).1)
  have jf : Integrable f (μ.withDensity a) := by
    rw [show μ.withDensity a = _ from d.area]
    exact j.smul_measure ENNReal.ofReal_ne_top
  have k := (integrable_withDensity_iff_integrable_smul' m fin).mp jf
  have e := integral_withDensity_eq_integral_toReal_smul m fin f
  rw [show μ.withDensity a = _ from d.area,integral_smul_measure,ENNReal.toReal_ofReal
    (by positivity : 0 ≤ 4*π),smul_eq_mul] at e
  simp only [smul_eq_mul,cv] at k e
  exact ⟨k,e.symm⟩

#print axioms transfer
end Bolza.Deformation.Metric
