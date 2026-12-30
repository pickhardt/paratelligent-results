import SeventeenShortest
import SeventeenRayleigh
import SixteenRadius

/-! # Systole and injectivity from a centered disk atlas

No shortest length, cylinder, Jacobian, multiplicity formula or
Poincaré inequality is an input to this theorem. The first gap is
the infimum of the Rayleigh quotients in orthonormal coordinates.
The systole is the infimum of positive deck translation lengths. -/
namespace Bolza.Tube.Centered
open Set Real MeasureTheory PeriodDisk
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {p : X → ℂ → X} (c : Centered p) (charts : ∀ x, Disk.Chart ν (p x))
include c charts

theorem construct :
    Nonempty (Immersion ν (systole p) (scaled p)) ∧
      sInf (displacements p) = cosh (systole p) := by
  obtain ⟨⟨_,⟨T⟩⟩,least⟩ := c.realized charts
  exact ⟨(T.plane c.move).immersion charts c.op c.center, least.csInf_eq⟩

theorem lower (high : 3.838878 ≤ firstGap ν p) :
    2*π ≤ systole p * sinh R ∧ 2.745426 < systole p := by
  obtain ⟨i⟩ := (c.construct charts).1
  have k := i.area_min (d := firstGap ν p) le_rfl high
  exact ⟨k,numerical_systole i.pos k⟩

theorem radius (high : 3.838878 ≤ firstGap ν p) :
    0.3547 < (Real.tanh (systole p / 4))^2 :=
  Disk.tanh_bound (c.lower charts high).2

theorem injective (high : 3.838878 ≤ firstGap ν p) (x : X) :
    Set.InjOn (p x) (Disk.patch 0.3547) :=
  Disk.embedded (c.construct charts).2 (c.lower charts high).2 x

#print axioms construct
#print axioms lower
#print axioms radius
#print axioms injective
end
end Bolza.Tube.Centered
