import RealAdapted

/-! Geometric localization. Existence and uniqueness are stated using
smooth maps and the induced integral markings. The realization of the
deformation is free to use any quintic model of the target. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 9000000
set_option maxRecDepth 13000

variable {ρ : Point → ℝ} {s : PeriodLaws} {b : SinglePole s.hom}
    {d : Density ρ} (k : FirstRelations ρ s.theory b)
    (u : Energy d) (v : MonicDisks ρ) (split : HodgeSplitting ρ)
    (pull : DeRhamPullback ρ s) (unif : Uniformization ρ s.hom)
    (eh : ClassicalEhresmann)

def Geometric (d : Density ρ) (hom : IntegralHomology) (x : Moduli) (r : ℝ) : Prop :=
  ∃ h : d.product.Q, ‖h‖ = r ∧ ‖h‖ ≤ 0.033 ∧
    ∃ E : Marked Moduli, Mapped ρ hom (d.product.quadratic.bel h) E ∧ E.point = x

include split pull unif in
theorem FirstRelations.actual_map {h : d.product.Q} (hh : ‖h‖ ≤ 0.033)
    {E : Marked Moduli} (adapt : Adapted (F := k.family d) (u.smooth (k.canonical d))
        (u.bundle (k.canonical d) v).toCoeffs (d.product.quadratic.bel h) E) :
    ∃ D : Marked Moduli, Mapped ρ s.hom (d.product.quadratic.bel h) D ∧
      (k.family d).atlas.periods D = (k.family d).atlas.periods E ∧ D.point = E.point := by
  let B := u.bundle (k.canonical d) v
  let p := (k.integrates u v split pull unif).select
  have ell := elliptic B.toCoeffs B.disk hh
  obtain ⟨D,m⟩ := unif.maps (u.smooth_bel (k.canonical d) v h) ell
  have ad := m.adapted k u v split pull ell
  have eq := (p.adapted_plane B.disk hh ad).symm.trans (p.adapted_plane B.disk hh adapt)
  exact ⟨D,m,eq,(k.family d).atlas.equal ((k.family d).torelli s.theory.torelli) _ _ eq⟩

include u v split pull unif eh in
theorem FirstRelations.localize (a : Parameters) :
    ∃ h : d.product.Q, ‖h‖ < 0.032845 ∧
      (∀ x, ‖d.product.quadratic.bel h x‖ < 0.01806475) ∧
      (∃ E : Marked Moduli, Mapped ρ s.hom (d.product.quadratic.bel h) E ∧
        (k.family d).atlas.periods E = Fixed.movingPlane a ∧ E.point = (Quintic.target a).moduli) ∧
      ∀ l : d.product.Q, ‖l‖ ≤ 0.033 → ∀ E : Marked Moduli,
        Mapped ρ s.hom (d.product.quadratic.bel l) E →
        (k.family d).atlas.periods E = Fixed.movingPlane a → l = h := by
  let B := u.bundle (k.canonical d) v
  have eq : Fixed.movingPlane a = (k.family d).atlas.periods (k.curve d eh a) :=
    s.theory.plane b.meromorphic (k.canonical d) eh a
  obtain ⟨h,hh,⟨E,ad,per,pt⟩,uniq⟩ := Geo.localize (F := k.family d)
    (u.smooth (k.canonical d)) B (k.integrates u v split pull unif)
    s.theory.torelli eh (k.fibration d eh a)
  obtain ⟨D,m,dp,dt⟩ := k.actual_map u v split pull unif (h := h) (by linarith) ad
  refine ⟨h,hh,fun x => ?_,⟨D,m,dp.trans (per.trans eq.symm),dt.trans pt⟩,?_⟩
  · exact lt_of_le_of_lt (B.disk.pointwise B.hnorm h x) (by linarith)
  · intro l hl R hm hr
    exact uniq l hl R (hm.adapted k u v split pull (elliptic B.toCoeffs B.disk hl)) (hr.trans eq)

#print axioms FirstRelations.actual_map
#print axioms FirstRelations.localize
end
end Bolza.Geo
