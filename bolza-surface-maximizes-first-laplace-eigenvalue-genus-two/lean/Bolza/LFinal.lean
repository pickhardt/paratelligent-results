import LCentered
import IGreenStokes

/-! # Real dimension on the centered surface

The chart area law supplies Stokes as well as all the measure transfers.
The systole gives the embedded disks. The last assertion is useful for
identifying the weak space with the six directions from the monic curve.
-/
namespace Bolza.WeakRank
open MeasureTheory Filter Topology Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 28000

theorem finite_scaled {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    IsFiniteMeasure (ENNReal.ofReal (4 * Real.pi) • ν) := by
  constructor
  simp

attribute [local instance] finite_scaled

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {p : X → ℂ → X} (c : Tube.Centered p)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (charts : ∀ x, Disk.Chart ν (p x))

include m

/-- The bound only needs embedded disks of the stated radius. -/
theorem embedded_upper (inj : ∀ x, Set.InjOn (p x) (Disk.patch 0.41)) :
    Module.rank ℝ ((canonical c (ENNReal.ofReal (4 * Real.pi) • ν)).core
      (stokes_scaled_of_charts c charts _ ENNReal.ofReal_ne_top)).diskTests.toLowering.harmonic ≤ 6 :=
  canonical_bound c m charts inj (stokes_scaled_of_charts c charts _ ENNReal.ofReal_ne_top)

/-- The upper bound required by the central spectral comparison. -/
theorem bolza_upper (sys : PeriodDisk.BolzaSystole p) :
    Module.rank ℝ ((canonical c (ENNReal.ofReal (4 * Real.pi) • ν)).core
      (stokes_scaled_of_charts c charts _ ENNReal.ofReal_ne_top)).diskTests.toLowering.harmonic ≤ 6 :=
  embedded_upper c m charts sys.embedded

/-- Any six independent real weak solutions span the entire space.
The argument passes through cardinal rank before using finite rank. -/
theorem span_eq (sys : PeriodDisk.BolzaSystole p)
    {W : Submodule ℝ (Lp ℂ 2 (ENNReal.ofReal (4 * Real.pi) • ν))}
    (inc : W ≤ ((canonical c (ENNReal.ofReal (4 * Real.pi) • ν)).core
      (stokes_scaled_of_charts c charts _ ENNReal.ofReal_ne_top)).diskTests.toLowering.harmonic)
    (dim : Module.finrank ℝ W = 6) :
    W = ((canonical c (ENNReal.ofReal (4 * Real.pi) • ν)).core
      (stokes_scaled_of_charts c charts _ ENNReal.ofReal_ne_top)).diskTests.toLowering.harmonic := by
  let V := ((canonical c (ENNReal.ofReal (4 * Real.pi) • ν)).core
    (stokes_scaled_of_charts c charts _ ENNReal.ofReal_ne_top)).diskTests.toLowering.harmonic
  have up : Module.rank ℝ V ≤ 6 := bolza_upper c m charts sys
  letI : Module.Finite ℝ V := Module.rank_lt_aleph0_iff.mp
    (up.trans_lt (by simpa using Cardinal.nat_lt_aleph0 6))
  rw [← Module.finrank_eq_rank ℝ V] at up
  have le : Module.finrank ℝ V ≤ 6 := by exact_mod_cast up
  change W ≤ V at inc
  change W = V
  exact Submodule.eq_of_le_of_finrank_eq inc
    (le_antisymm (Submodule.finrank_mono inc) (le.trans dim.symm.le))

#print axioms embedded_upper
#print axioms bolza_upper
#print axioms span_eq
end
end Bolza.WeakRank
