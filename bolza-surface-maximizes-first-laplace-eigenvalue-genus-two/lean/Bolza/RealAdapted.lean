import RealMaps
import RealGenerators

/-! Every realization of a harmonic tensor by an actual curve induces
the weak period-plane condition. No marked period or transport is
part of the map supplied by smooth integrability. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge
open scoped ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 7000000
set_option maxRecDepth 11000

variable {ρ : Point → ℝ} {s : PeriodLaws} {b : SinglePole s.hom}
    {d : Density ρ} (k : FirstRelations ρ s.theory b)
    (u : Energy d) (v : MonicDisks ρ) (split : HodgeSplitting ρ)
    (pull : DeRhamPullback ρ s) (unif : Uniformization ρ s.hom)

include split pull in
theorem Mapped.adapted {ν : Point → ℂ} {E : Marked Moduli}
    (ell : Elliptic ν) (m : Mapped ρ s.hom ν E) :
    Adapted (F := k.family d) (u.smooth (k.canonical d))
      (u.bundle (k.canonical d) v).toCoeffs ν E := by
  obtain ⟨q,f,h,sm,cf,act⟩ := m
  intro z hz
  rw [h] at hz
  obtain ⟨g,hg,rfl⟩ := (s.paths q).generators z hz
  obtain ⟨α,loc,lin,eq⟩ := pull.read b sm cf act g hg
  obtain ⟨w,cl,per,typ⟩ := u.readForm b (k.canonical d) split loc lin
  refine ⟨w,cl,per.trans eq,?_⟩
  filter_upwards [typ] with t ht
  simp only [endomorphism_eq] at ht
  exact linear_type _ _ _ _ (J_C _ (ell.lt t)) ht

include split pull unif in
theorem FirstRelations.integrates :
    Integrates (F := k.family d) (u.smooth (k.canonical d))
      (u.bundle (k.canonical d) v).toCoeffs := by
  intro h ell
  obtain ⟨E,he⟩ := unif.maps (u.smooth_bel (k.canonical d) v h) ell
  exact ⟨E,he.adapted k u v split pull ell⟩

#print axioms Mapped.adapted
#print axioms FirstRelations.integrates
end
end Bolza.Geo
