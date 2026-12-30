import PContour
import QFoPlane
import QFoLocal

/-! # Realizing arbitrary periods by smooth closed forms

Evaluation of the two monic differentials on every regular cycle is
part of the primitive comparison. Integer coordinates commute with
complex conjugation, so the same comparison holds on the conjugate
plane. Together they provide all four complex period coordinates. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory
open scoped ComplexConjugate
open private Bolza.Geo.integrate_modes from RealIntegrals
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem unit_integral (x y : Weights) (l : Cycle) :
    (∫ t in Set.Ioc (0:ℝ) 1, harmonicForm (fun _ => 1) x y (visit l t) (deriv l.x t)) =
      x 0 * l.period 0 0 + x 1 * l.period 1 0 +
        conj (y 0 * l.period 0 0 + y 1 * l.period 1 0) := by
  have h (w : Weights) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
      oneForm (fun _ => 1) w (visit l t) * deriv l.x t =
      w 0 * l.form 0 0 t + w 1 * l.form 1 0 t := by
    simpa [speed] using along_cycle (fun _ => 1) (fun _ => one_pos) l w t
      (Set.Ioc_subset_Icc_self ht)
  have a := Bolza.Geo.integrate_modes l x
  have b := Bolza.Geo.integrate_modes l y
  have e : IntegrableOn (fun t => conj (y 0 * l.form 0 0 t + y 1 * l.form 1 0 t))
      (Set.Ioc (0:ℝ) 1) := Complex.conjCLE.toContinuousLinearMap.integrable_comp b.1
  rw [← a.2,← b.2,← integral_conj,← integral_add a.1 e]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro t ht
  simp only [harmonicForm,h x t ht,h y t ht]

namespace PeriodFrame
variable (a : PeriodFrame)

private def repeated (l : Cycle) : Curves :=
  fun _ => a.hom.read Quintic.base (Quintic.base.loop l.x l.y)

private theorem evaluate_column (l : Cycle) (x : Weights) :
    evaluate (a.repeated l) ((a.paths Quintic.base).columns x) 0 =
      x 0 * l.period 0 0 + x 1 * l.period 1 0 := by
  have h (i : Fin 2) :
      evaluate (a.repeated l) (rawPeriods a.reference (monic i.val)) 0 = l.period i.val 0 := by
    rw [← a.coords (a.monic_period i)]
    exact (a.monic_period i l).trans (congrFun
      (raw_monic (fun _ => l) ⟨i.val,by omega⟩) 0)
  have h₀ : evaluate (a.repeated l) (rawPeriods a.reference (monic 0)) 0 = l.period 0 0 := h 0
  have h₁ : evaluate (a.repeated l) (rawPeriods a.reference (monic 1)) 0 = l.period 1 0 := h 1
  change evaluate _ ((a.paths Quintic.base).period (fun t => x 0 + x 1*t)) 0 = _
  rw [a.columns,map_add,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₀,h₁]

theorem unit_forms (z : Ambient) :
    ∃ β : TangentForm, LocallyExact (fun _ => 1) β ∧ ∀ l : Cycle,
      (∫ t in Set.Ioc (0:ℝ) 1, β (visit l t) (deriv l.x t)) =
        ∑ j, (a.hom.read Quintic.base (Quintic.base.loop l.x l.y) j : ℂ) * z j := by
  have k := a.pairing.of_primitives a.primitives Quintic.base
  obtain ⟨x,y,eq⟩ := k.decompose z
  refine ⟨_,unit_harmonic x y,?_⟩
  intro l
  rw [unit_integral]
  change _ = evaluate (a.repeated l) z 0
  rw [eq,map_add (evaluate (a.repeated l)),eval_bar,Pi.add_apply,bar,a.evaluate_column,a.evaluate_column]

#print axioms unit_forms
end PeriodFrame
end
end Bolza.Geo
