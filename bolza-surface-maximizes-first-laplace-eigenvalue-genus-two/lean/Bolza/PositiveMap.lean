import PositiveType
import PositiveArea
import PositiveWedge
import RealPull
import RealGenerators

/-! Orientation is a conclusion. An antihomology sign would make
the symplectic area nonpositive on the pullback of any holomorphic
class. A single nonzero class has strictly positive pullback area by
pointwise type, the integral comparison and the Riemann relation. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge
open scoped ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem PeriodLaws.nonzero (s : PeriodLaws) (q : Quintic) :
    ∃ z ∈ (s.paths q).plane, z ≠ 0 := by
  apply (Submodule.ne_bot_iff _).mp
  intro h
  have r := s.rank q q.six
  rw [h] at r
  simp at r

variable {ρ : Point → ℝ} {s : PeriodLaws} {b : SinglePole s.hom}
  {d : Density ρ} (k : FirstRelations ρ s.theory b) (u : Energy d)
  (split : HodgeSplitting ρ) (pull : DeRhamPullback ρ s)
  {a c : Point → ℂ} {q : Quintic} {f : Quintic.base.Curve ≃ₜ q.Curve}

include k u split pull in
theorem Conformal.positive (cf : Conformal ρ a c q f) (sm : SmoothMap q f)
    (pos : ∀ t v, v ≠ 0 → 0 < (conj v * endomorphism a c t v).im) :
    Positive s.hom q f := by
  obtain ⟨e,sign,act⟩ := s.hom.natural _ _ f
  rcases sign with yes | no
  · exact ⟨e,yes,act⟩
  exfalso
  obtain ⟨z,hz,nz⟩ := s.nonzero q
  have nonneg := s.positive q z hz
  obtain ⟨g,hg,rfl⟩ := (s.paths q).generators z hz
  obtain ⟨α,loc,lin,eq⟩ := pull.read b sm cf act g hg
  obtain ⟨w,cl,per,typ⟩ := u.readForm b (k.canonical d) split loc lin
  have h := per.trans eq
  have nonzero : (u.smooth (k.canonical d)).periods w ≠ 0 := by
    rw [h]
    exact (map_ne_zero_iff _ (Change.complexify e).injective).mpr nz
  have area := positiveWedge u (k.canonical d) w cl nonzero (positiveArea w.1 w.2 (by
    filter_upwards [typ] with t ht
    exact positiveType (a t) (c t) _ _ (pos t) ht))
  have real (v : Ambient) : bar (Change.complexify e v) = Change.complexify e (bar v) :=
    (Change.real e v).symm
  rw [h,real,reverse_cross e no,mul_neg,Complex.neg_re] at area
  exact (not_lt.mpr nonneg) (neg_pos.mp area)

#print axioms PeriodLaws.nonzero
#print axioms Conformal.positive
end
end Bolza.Geo
