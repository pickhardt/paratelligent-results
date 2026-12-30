import RealPull
import GeoLocalization

/-! A geometric realization specifies a smooth homeomorphism of
compactified polynomial curves. Its induced marking is checked on
every continuous loop, including loops through ramification points. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge SmoothFields
open scoped ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000

def Mapped (ρ : Point → ℝ) (h : IntegralHomology) (ν : Point → ℂ) (E : Marked Moduli) : Prop :=
  ∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve, E.point = q.moduli ∧
    SmoothMap q f ∧ Conformal ρ (linearPart ν) (antiPart ν) q f ∧
    ∀ l : unitInterval → Quintic.base.Curve, Continuous l → l 1 = l 0 →
      h.read q (f ∘ l) = MarkedCycles.transpose E.change (h.read Quintic.base l)

theorem Uniformization.maps {ρ : Point → ℝ} {h : IntegralHomology}
    (unif : Uniformization ρ h) {ν : Point → ℂ}
    (smooth : ν ∈ (Probe.canonical ρ).tensor) (e : Elliptic ν) :
    ∃ E : Marked Moduli, Mapped ρ h ν E := by
  obtain ⟨l,r⟩ := (Probe.canonical ρ).smooth_J smooth e
  have sq : ∀ x v, endomorphism (linearPart ν) (antiPart ν) x
      (endomorphism (linearPart ν) (antiPart ν) x v) = -v := by
    intro x v
    rw [endomorphism_eq,endomorphism_eq,J_square _ (e.lt x)]
  have pos : ∀ x v, v ≠ 0 → 0 < (conj v * endomorphism (linearPart ν) (antiPart ν) x v).im := by
    intro x v hv
    rw [endomorphism_eq]
    exact J_positive _ (e.lt x) v hv
  obtain ⟨q,f,⟨g,hg,act⟩,sm,cf⟩ := unif _ l _ r sq pos
  exact ⟨⟨q.moduli,g,hg⟩,q,f,rfl,sm,cf,act⟩

theorem Mapped.target {ρ : Point → ℝ} {h : IntegralHomology} {ν : Point → ℂ}
    {E : Marked Moduli} (m : Mapped ρ h ν E) {p : Quintic} (e : E.point = p.moduli) :
    ∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve, SmoothMap q f ∧
      Conformal ρ (linearPart ν) (antiPart ν) q f ∧ Positive h q f ∧
      ∃ g : Mobius, g.act '' q.branch = p.branch := by
  obtain ⟨q,f,eq,sm,cf,act⟩ := m
  exact ⟨q,f,sm,cf,⟨E.change,E.symp,act⟩,(q.moduli_eq p).mp (eq.symm.trans e)⟩

#print axioms Uniformization.maps
#print axioms Mapped.target
end
end Bolza.Geo
