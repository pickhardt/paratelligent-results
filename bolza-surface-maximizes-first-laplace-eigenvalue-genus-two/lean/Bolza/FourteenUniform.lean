import FourteenChart
import BolzaUniform

/-! Centered bracket data now determine the input curve to the period
theorem. There is no intermediate box or chart choice in the hypotheses. -/
namespace Bolza.Geo.UniformContours
open MeasureTheory PeriodSym.Curve PC
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6600000
set_option maxRecDepth 14000

variable {ρ : Point → ℝ} (s : Separate) (m : HyperbolicData ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (ex : DeRhamExact s.hom) (u : Energy m.density)
    (H : SurfaceLaw) (eh : ClassicalEhresmann) (B : Wide.Polarization)
    {x : Moduli} {g f V : ℝ} (A : ChartTensor.Centered x g f V)
    (hg : g < 0.104) (hf : f < 7.82) (hv : V < 0.00554)

include s m k t B A hg hf hv in
theorem inChart : ∃ a : Parameters, (Quintic.target a).moduli = x :=
  A.representative B ((s.first m.density k t).family m.density).secondKind hg hf hv

def fromCentered : PeriodData (Deformed m.density x) := by
  let h := inChart s m k t B A hg hf hv
  exact h.choose_spec ▸ periodData s m k t ex u H eh h.choose

include s m k t ex u H eh B A hg hf hv in
theorem locate : ∃ h : m.density.product.Q, ‖h‖ < 0.032845 ∧
    (∀ p, ‖m.density.product.quadratic.bel h p‖ < 0.01806475) ∧
    ∃ q : Quintic, ∃ φ : Quintic.base.Curve ≃ₜ q.Curve,
      Realizes ρ (m.density.product.quadratic.bel h) q φ ∧ q.moduli = x := by
  obtain ⟨a,ha⟩ := inChart s m k t B A hg hf hv
  obtain ⟨h,hb,hp,⟨q,φ,hr,_,e⟩,_⟩ := quintic s m k t ex u H eh a
  exact ⟨h,hb,hp,q,φ,hr,((Quintic.moduli_eq q (Quintic.target a)).2 e).trans ha⟩

#print axioms inChart
#print axioms fromCentered
#print axioms locate
end
end Bolza.Geo.UniformContours
