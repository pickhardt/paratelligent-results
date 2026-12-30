import HMonicMeas
import WCorePeriods
import WCoreLinear

/-! # Real dimension of the analytic and weak spaces

The analytic space lies in the weak kernel by Stokes. The upper
bound uses cardinal dimension to rule out an infinite-dimensional
space before taking its finite rank.
-/
namespace Bolza.Geo.MonicFrames
open MeasureTheory Quasi.Weight Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p} {μ : Measure X}

/-- Real span of the analytic coefficients, identified almost everywhere. -/
def analyticSpan (c : Tube.Centered p) (μ : Measure X) : Submodule ℝ (L μ) :=
  Submodule.span ℝ {u | ∃ v : X → ℂ, (u : X → ℂ) =ᵐ[μ] v ∧ AnalyticSection p (square c) v}

variable [CompactSpace X] [IsFiniteMeasure μ]

theorem analytic_le (s : Stokes c μ) :
    analyticSpan c μ ≤ ((canonical c μ).core s).diskTests.toLowering.harmonic := by
  apply Submodule.span_le.mpr
  rintro u ⟨v,rep,hol⟩
  exact analytic_mem _ rep hol

theorem rank_from_six {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {V W : Submodule ℝ Y} (inc : W ≤ V) (dim : Module.finrank ℝ W = 6)
    (upper : Module.rank ℝ V ≤ 6) : Module.finrank ℝ V = 6 := by
  letI : Module.Finite ℝ V := Module.rank_lt_aleph0_iff.mp
    (upper.trans_lt (by simpa using Cardinal.nat_lt_aleph0 6))
  apply le_antisymm
  · rw [← Module.finrank_eq_rank ℝ V] at upper
    exact_mod_cast upper
  · exact dim.symm.le.trans (Submodule.finrank_mono inc)

#print axioms analytic_le
#print axioms rank_from_six
end
end Bolza.Geo.MonicFrames
