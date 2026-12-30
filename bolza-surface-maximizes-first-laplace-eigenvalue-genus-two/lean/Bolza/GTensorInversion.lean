import GTensorPhase
import GTensorScalar
import GTensorTwist
import GSplitGraph

/-! # The closed gradient graph is invariant under inversion -/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    (c : Tube.Centered p) (h : Patches q) (b : MirrorGerm p q.orbit.mirrors)

theorem inversion_graph (v : Lp ℝ 2 (area ν) × Lp ℂ 2 (area ν)) :
    (Green.Tensor.pull (inversion q) (inversion_mp q) v.1,
      Green.Tensor.twist (inversion q) (inversion_mp q) (inversionPhase q b)
        (inversionPhase_unit q b) (inversionPhase_measurable c h b) v.2) ∈
        (Green.gradientGraph (area ν) p).space ↔
      v ∈ (Green.gradientGraph (area ν) p).space := by
  refine Green.gradientGraph_inv (area ν) p (inversion q) (inversion_mp q) _ _
    (fun x z => inversionPhase q b x * star z)
    (Green.Tensor.pull_ae _ _) (Green.Tensor.twist_ae _ _ _ _ _)
    (inversion_smooth b) (inversion_chain b) (inverse_inversion_smooth b) ?_ v
  intro x z w e
  have nz := norm_ne_zero_iff.mp ((inversionPhase_unit q b x).trans_ne one_ne_zero)
  exact star_injective (mul_left_cancel₀ nz e)

#print axioms inversion_graph
end
end Bolza.Quasi.Surface
