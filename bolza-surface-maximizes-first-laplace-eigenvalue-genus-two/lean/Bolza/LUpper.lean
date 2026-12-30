import LTrace
import LDimension

/-! # Real rank from a uniform evaluation bound on weak solutions -/
namespace Bolza.WeakRank
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

theorem upper {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (H : Submodule ℝ (Lp ℂ 2 μ)) (turn : ∀ u ∈ H, (-Complex.I) • u ∈ H)
    {C : ℝ} (point : ∀ u ∈ H, ∀ᵐ x ∂μ, ‖u x‖^2 ≤ C * ‖u‖^2)
    (small : μ.real Set.univ * C < 4) : Module.rank ℝ H ≤ 6 := by
  apply dimension H turn
  intro v hv mem
  apply too_many (C:=C) hv
  · intro c
    exact point _ (H.sum_mem fun i _ => smul_mem H turn (c i) (mem i))
  · simpa only [Fintype.card_fin,Nat.cast_ofNat] using small

#print axioms upper
end
end Bolza.WeakRank
