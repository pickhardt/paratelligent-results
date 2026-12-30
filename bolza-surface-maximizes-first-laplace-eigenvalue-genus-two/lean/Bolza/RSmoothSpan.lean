import RSmEnergy
import RSmLocal
import PPeSpan

/-! # The first-kind differentials on the Bolza curve

First decompose the form on the central curve by the smooth splitting.
The exact part has zero energy. Reading the resulting identity on the
two measurable sheets and using continuity on each ordinary chart
recovers the coefficient at every unramified finite point.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodSym.Curve GeoProducts MeasureTheory
open private Bolza.Geo.ordinary_recovery from PPeSpan
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12500

theorem smooth_span {ρ : Point → ℝ} {d : Density ρ} (u : Energy d)
    (split : HodgeSplitting (fun _ => 1)) (f : Diff) (hf : FirstForm f) :
    ∃ c e : ℂ, ∀ x y : ℂ, y^2 = P x → y ≠ 0 → f x y = (c + e*x)/y := by
  obtain ⟨w,x,y,h⟩ := split _ (first_exact f hf)
  have ae := first_ae u f w x y h
  refine ⟨x 0,x 1,Bolza.Geo.ordinary_recovery f hf.1 _ _ ?_⟩
  filter_upwards [d.sheets.pull ae true,d.sheets.pull ae false] with z pos neg
  intro v hv
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hv.trans (sheet_sq z).symm) with rfl|rfl
  · exact pos
  · exact neg

#print axioms smooth_span
end
end Bolza.Geo
