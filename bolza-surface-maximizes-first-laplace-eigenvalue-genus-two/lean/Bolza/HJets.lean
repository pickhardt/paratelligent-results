import HOneForm
import FifteenNorm
import Mathlib.MeasureTheory.Function.L2Space

/-! Finiteness of every bracket follows from the uniform disk estimates. -/
namespace Bolza.Crossing
open MeasureTheory Metric Topology Filter Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p}

def unitPair (μ : Measure X) [IsFiniteMeasure μ]
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z) (a : Fin 2 → OneForm c) :
    JetPair μ where
  u i := (a i).jet
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  w_zero _ := rfl
  integrable j i l := by
    have b : MemLp (B j (fun t => (a t).jet) i l) ⊤ μ := by
      unfold B
      refine memLp_finset_sum _ (f := fun r x =>
        (-1:ℂ)^r * ((j+1).choose r : ℂ) * ((j+1).choose (j-r) : ℂ) *
          (a i).jet r x * (a l).jet (j-r) x) ?_
      intro r _
      exact ((a l).jet_mem m μ (j-r)).mul' (((a i).jet_mem m μ r).const_mul _)
    simpa only [one_mul] using
      ((b.norm.mono_exponent (by exact le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq)

end
end Bolza.Crossing
