import RealLocalization

/-! The scalar deformation predicate in the global argument can use
geometric representatives. Only the separate spectral application
needs a reduction from the gap condition to the coefficient box. -/
namespace Bolza.Geo.FirstRelations
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 7500000
set_option maxRecDepth 11000

variable {ρ : Point → ℝ} {s : PeriodLaws} {b : SinglePole s.hom}
    {d : Density ρ} (k : FirstRelations ρ s.theory b)
    (u : Energy d) (v : MonicDisks ρ) (split : HodgeSplitting ρ)
    (pull : DeRhamPullback ρ s) (unif : Uniformization ρ s.hom)
    (eh : ClassicalEhresmann)

include k u v split pull unif in
theorem origin (x : Moduli) (z : Geometric d s.hom x 0) : x = Quintic.base.moduli := by
  obtain ⟨h,e,l,E,m,pt⟩ := z
  let B := u.bundle (k.canonical d) v
  exact Geo.atZero (F := k.family d) (u.smooth (k.canonical d)) B
    (k.integrates u v split pull unif) s.theory.torelli x
    ⟨h,e,l,E,m.adapted k u v split pull (elliptic B.toCoeffs B.disk l),pt⟩

def periodData (a : Parameters) : PeriodData (Geometric d s.hom (Quintic.target a).moduli) := by
  let B := u.bundle (k.canonical d) v
  apply restrictPeriod (Geo.periodData (F := k.family d) (u.smooth (k.canonical d)) B
    (k.integrates u v split pull unif) s.theory.torelli eh (k.fibration d eh a))
  rintro r _ ⟨h,e,l,E,ad,pt⟩
  obtain ⟨D,m,_,eq⟩ := k.actual_map u v split pull unif (h := h) l ad
  exact ⟨h,e,l,D,m,eq.trans pt⟩

#print axioms origin
#print axioms periodData
end
end Bolza.Geo.FirstRelations
