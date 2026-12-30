import RSmooth
import RCoAnnulus
import PBoundary
import PPeriods

/-! # The contour law on the fixed curve

A common affine bound keeps the four reference integrals unchanged.
The smooth pairing can therefore be evaluated on a representative supported
away from the pole. Its integral is the integral on the annulus. -/
namespace Bolza.Geo.PeriodFrame
open PC PC.Bilinear PC.MarkedCycles PeriodHodge InfinityChart Filter Topology MeasureTheory
open PeriodSym.Curve GeoProducts SmoothH1 Pole
open private Bolza.Geo.cycle_radius from PPeriods
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000

theorem contour (a : PeriodFrame) (bound : BettiBound) {ρ : Point → ℝ} {d : Density ρ}
    (u : Energy d) : MonicContour a.reference := by
  intro p q hp g hg series _ i
  obtain ⟨m⟩ := series
  have ext := hp.monic_extension i
  obtain ⟨v,_⟩ := InfinityChart.taylor ext
  obtain ⟨F,hF,_,dF,_⟩ := v.normalized_primitive ext
  refine ⟨F,hF,dF,?_⟩
  have circle := v.circle m hF dF
  choose r hr using fun j => Bolza.Geo.cycle_radius (a.reference j)
  obtain ⟨M,hM⟩ := (Set.finite_range r).bddAbove
  obtain ⟨α,hα,agree,ev⟩ := Pole.annular_excision hp hg m i dF circle M
  obtain ⟨si,cross⟩ := a.smooth_cross bound u i α hα
  have coords : a.periods (exactForms.mkQ ⟨α,hα⟩) = rawPeriods a.reference g := by
    funext j
    let l := a.reference j
    change integrate l (exactForms.mkQ ⟨α,hα⟩) = _
    rw [integrate_mk]
    change (∫ t in Set.Ioc (0:ℝ) 1, α (visit l t) (deriv l.x t)) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv l.x t * g (l.x t) (l.y t)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have h := Set.Ioc_subset_Icc_self ht
    have b : ‖abscissa (visit l t)‖ ≤ M := by
      rw [visit_x l t h]
      exact (hr j t h).trans (hM (Set.mem_range_self j))
    change α (visit l t) (deriv l.x t) = deriv l.x t * g (l.x t) (l.y t)
    rw [agree _ (visit_regular l t h) b,visit_x l t h,visit_y l t h]
  rw [coords] at cross
  filter_upwards [circle] with s hs
  exact cross.trans ((ev si).trans hs.symm)

#print axioms contour
end
end Bolza.Geo.PeriodFrame
