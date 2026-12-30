import RExact
import RMonic
import QMap

/-! # Smooth bilinear identity from first-kind pairing

Choose the harmonic representative by matching the four periods.
Injectivity of the period map identifies the difference with an exact form.
The energy identity kills this exact correction. -/
namespace Bolza.Geo.PeriodFrame
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts SmoothH1 Pole Quintic
open scoped ComplexConjugate InnerProductSpace
open private Bolza.Geo.unit_integral Bolza.Geo.PeriodFrame.repeated Bolza.Geo.PeriodFrame.evaluate_column from QForms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem harmonic_read (a : PeriodFrame) (x y : Weights) :
    a.periods (exactForms.mkQ (⟨harmonicForm (fun _ => 1) x y, unit_harmonic x y⟩ : closed)) =
      (a.paths base).columns x + bar ((a.paths base).columns y) := by
  apply a.determined
  intro l
  rw [integrate_mk]
  change (∫ t in Set.Ioc (0:ℝ) 1, harmonicForm (fun _ => 1) x y (visit l t) (deriv l.x t)) = _
  rw [Bolza.Geo.unit_integral]
  change _ = evaluate (Bolza.Geo.PeriodFrame.repeated a l) ((a.paths base).columns x + bar ((a.paths base).columns y)) 0
  rw [map_add (evaluate (Bolza.Geo.PeriodFrame.repeated a l)),eval_bar,Pi.add_apply,bar,Bolza.Geo.PeriodFrame.evaluate_column a,Bolza.Geo.PeriodFrame.evaluate_column a]

theorem smooth_cross (a : PeriodFrame) (bound : BettiBound) {ρ : Point → ℝ} {d : Density ρ}
    (u : Energy d) (i : Fin 2) (α : TangentForm) (hα : LocallyExact (fun _ => 1) α) :
    sheetInt (integrand i α) ∧
    Bilinear.cross (rawPeriods a.reference (monic i.val)) (a.periods (exactForms.mkQ ⟨α,hα⟩)) =
      total (integrand i α) := by
  let A : closed := ⟨α,hα⟩
  obtain ⟨x,y,e⟩ := (a.pairing.of_primitives a.primitives base).decompose (a.periods (exactForms.mkQ A))
  let B : closed := ⟨harmonicForm (fun _ => 1) x y,unit_harmonic x y⟩
  have eq : exactForms.mkQ (A - B) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact (a.periods_bijective bound).1 (e.trans (a.harmonic_read x y).symm)
  obtain ⟨w,hw⟩ := (zero_iff _).mp eq
  obtain ⟨int,tot⟩ := exact_correction α x y w hw u i
  exact ⟨int, (congrArg (Bilinear.cross (rawPeriods a.reference (monic i.val))) e).trans
    ((harmonic_cross d a i x y).trans tot.symm)⟩

#print axioms smooth_cross
end
end Bolza.Geo.PeriodFrame
