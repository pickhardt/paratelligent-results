import CentralMetric
import CentralResidue

/-! The first-kind periods lie in the actual period plane on the
central fiber. This is forced by the single-pole relation and the
Hermitian wedge law, independently of the choice of local parameter. -/
namespace Bolza.Geo.CentralPairing
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

variable {ρ : Point → ℝ} (s : PeriodLaws) {b : SinglePole s.hom}
    (k : CentralPairing ρ b) (d : Density ρ)

include k d in
theorem first : FirstRelations ρ s.theory b where
  finite := k.finite
  hol f hf := (canonical s k d).of_cross (s.paths Quintic.base).plane
    (s.central_mem b) _ (b.first_cross f hf)
  wedge := k.wedge

include k d in
theorem plane :
    (s.paths Quintic.base).plane =
      Submodule.span ℂ (Set.range b.meromorphic.data.reference.raw) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    apply (canonical s k d).of_cross _ (fun i => Submodule.subset_span (Set.mem_range_self i))
    exact fun j => (s.paths Quintic.base).isotropic (s.riemann _) v hv _ (s.central_mem b j)
  · rintro _ ⟨j,rfl⟩
    exact s.central_mem b j

#print axioms first
#print axioms plane
end
end Bolza.Geo.CentralPairing
