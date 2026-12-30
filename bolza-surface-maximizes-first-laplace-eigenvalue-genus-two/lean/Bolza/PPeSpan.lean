import PPePair

/-! # The first-kind differential in the ordinary affine chart

Periods determine the coefficients almost everywhere. To recover the
actual germ near an arbitrary regular point, choose the local analytic
square root through that point and use continuity on that sheet.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

private theorem ordinary_recovery (f : Diff) (hf : Regular f) (u v : ℂ)
    (he : ∀ᵐ x : ℂ, ∀ y : ℂ, y^2 = P x → f x y = (u + v*x) / y) :
    ∀ x y : ℂ, y^2 = P x → y ≠ 0 → f x y = (u + v*x) / y := by
  intro x y hxy hy
  let p : Point := some ⟨x,y,hxy⟩
  have hp : P (abscissa p) ≠ 0 := by
    change P x ≠ 0
    rw [← hxy]
    exact pow_ne_zero _ hy
  let w := LocalX.root p
  have hw : AnalyticAt ℂ w x := LocalX.analytic p hp
  have wx : w x = y := LocalX.root_center p hp
  have nz : w x ≠ 0 := wx ▸ hy
  have sq (z) : w z ^ 2 = P z := LocalX.equation p hp z
  obtain ⟨F,hF,h⟩ := hf id w x analyticAt_id hw (Eventually.of_forall sq)
  have eq : ∀ᶠ z in 𝓝 x, F z = f z (w z) := by
    filter_upwards [h,hw.continuousAt.eventually_ne nz] with z hz hn
    simpa only [id_eq,deriv_id,one_mul] using hz hn
  have hc : ContinuousAt (fun z => F z - (u + v*z)/w z) x :=
    hF.continuousAt.sub ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      hw.continuousAt nz)
  rw [← wx,← eq.self_of_nhds]
  by_contra e
  have ev := hc.eventually_ne (sub_ne_zero.mpr e)
  have fr := mem_closure_iff_frequently.mp (Measure.dense_of_ae he x)
  obtain ⟨z,hz,hn,heq⟩ := (fr.and_eventually (ev.and eq)).exists
  exact hn (sub_eq_zero.mpr (heq.trans (hz _ (sq z))))

theorem PeriodFrame.first_span (a : PeriodFrame) (f : Diff) (hf : FirstForm f)
    (z : Ambient) (hz : HasPeriods a.hom f z) :
    ∃ c d : ℂ, (∀ x y : ℂ, y^2 = P x → y ≠ 0 → f x y = (c + d*x) / y) ∧
      z = (a.paths Quintic.base).period (fun x => c + d*x) := by
  obtain ⟨c,d,eq,he⟩ := a.columns_first hf hz
  exact ⟨c,d,ordinary_recovery f hf.1 c d he,eq⟩

#print axioms PeriodFrame.first_span
end
end Bolza.Geo
