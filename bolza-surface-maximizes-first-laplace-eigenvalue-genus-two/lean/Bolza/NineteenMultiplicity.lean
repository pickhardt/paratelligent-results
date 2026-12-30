import NineteenOverlap
import NineteenAtlas
import NineteenBlock
import NineteenIsometry

/-! # Exact multiplicities from local isometries and raw columns -/
namespace Bolza.Quasi.Surface
open Lens MeasureTheory Mirrors Filter Topology
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
variable {X : Type} [MeasurableSpace X] {p : X → ℂ → X} {μ : Measure X}

def Isometric (p : X → ℂ → X) (frame : Frame μ) :=
  ∀ i x, ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, (fun z => frame.g i (Tube.scaled p x z)) =ᶠ[𝓝 0]
    fun z => Tube.scaled p (frame.g i x) (A z)

namespace Trials
variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ]
    {s : Resolution μ p} {vol : μ.real Set.univ = 4*Real.pi}
    {g : TriangleCover (s.model vol) Triangle.P Triangle.Q} {frame : Frame μ}
    (a : Trials s vol g frame)
    (centered : ∀ x, p x 0 = x) (words : Words g.tiles frame)
    (iso : Isometric p frame) (c : Cluster s.lam)

include a centered words iso c in
theorem multiplicity :
    (∀ i, s.lam i = s.lam 0 ↔ i < 3) ∧
    (∀ i, s.lam i = s.lam 3 ↔ 3 ≤ i ∧ i < 7) := by
  have blocks (i : Fin 3) : s.b.Block s.lam (frame.pull i) :=
    s.block frame i (orthogonal_pull _ (iso i))
  let v := a.input centered words
  exact ⟨c.triple_of_overlap s.b (tAction frame a.lawT) (blocks 1) (blocks 2) (v.hitsT c),
    c.quartet_of_overlap s.b (uAction frame a.lawU) (blocks 1).twice
      (blocks 2) (blocks 1) (v.hitsU c)⟩

#print axioms multiplicity
end Trials
end
end Bolza.Quasi.Surface
