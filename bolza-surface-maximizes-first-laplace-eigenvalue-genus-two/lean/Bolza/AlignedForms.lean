import Aligned
import Natural
import ExactLoops
import ExactDeRham
import ClassicalPairing
import ChosenBasis

/-! Derive the laws for the common marking from target-curve
integration. The domain of each integral stays fixed. Only its
coordinates in integral homology and cohomology change. -/
namespace Bolza.Geo
open PC PeriodHodge PeriodSym.Curve
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 9000

variable {ρ : Point → ℝ}

namespace Separate
variable (s : Separate)

def withPeriods (t : Natural.Primitives s.hom s.paths) : Markings where
  toSeparate := s
  integrate := t.integrate

def central (k : BilinearLaws ρ s.hom) := k.pole s.basis s.basis_read

theorem pairing (k : BilinearLaws ρ s.hom) : CentralPairing ρ (s.central k) :=
  k.central s.basis s.basis_read
end Separate

namespace Markings
variable (s : Markings)

theorem normalized (t : Natural.Primitives s.hom s.paths) :
    Natural.Primitives s.laws.hom s.laws.paths := by
  intro q g hg
  obtain ⟨A,ha⟩ := t q g hg
  refine ⟨A,?_⟩
  intro γ arc cl
  rw [ha γ arc cl]
  change _ = ∑ j, ((s.change q).act (s.hom.read q (fun t => γ t)) j : ℂ) *
    (s.aligned q).period g j
  rw [s.period q g hg, Gauge.pair]

theorem first {b : SinglePole s.hom} (k : CentralPairing ρ b) (d : Density ρ) :
    FirstRelations ρ s.laws.theory (s.pole b) :=
  CentralPairing.first s.laws (b := s.pole b) ⟨k.finite,k.wedge⟩ d

theorem base_plane {b : SinglePole s.hom} (k : CentralPairing ρ b) (d : Density ρ) :
    (s.paths Quintic.base).plane =
      Submodule.span ℂ (Set.range b.meromorphic.data.reference.raw) := by
  have h : (s.paths Quintic.base).plane = (s.laws.paths Quintic.base).plane := by
    change _ = (s.aligned Quintic.base).plane
    rw [s.plane]
    have r : representative Quintic.base.moduli = Quintic.base := by
      unfold representative
      exact if_pos rfl
    rw [r]
  exact h.trans (CentralPairing.plane s.laws (b := s.pole b) ⟨k.finite,k.wedge⟩ d)

#print axioms normalized
#print axioms first
#print axioms base_plane
end Markings
end
end Bolza.Geo
