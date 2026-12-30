import TwentyThree
import TwentyDistinct
import TwentySlots
import TwentyPair
import TwentyPrimary

/-! # Restricting the six-disk sum to three specified labels -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
open Mirrors.Flag

theorem support (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T)
    (j : Fin 6) (a : q.grid.chart k z ∈ q.disk j '' Window.innerDisk) :
    j = (split k).1 ∨ j = leftSlot k ∨ j = rightSlot k := by
  have d : Function.Injective (fun l => q.disk l 0) := by
    simp only [disk,Function.comp_apply,centered.center]
    exact Frame.distinct (f:=q.mirrors) q.lift centered q.lengths
  have h := q.three_centers k hz j a
  simp only [q.origin,q.leftSlot_center,q.rightSlot_center,
    show ∀ b, q.disk j 0 = q.disk b 0 ↔ j = b from fun _ => d.eq_iff] at h
  exact h

theorem three_terms (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T) :
    ∀ᶠ w in 𝓝 (0:ℂ), let x := Tube.scaled p (q.grid.chart k z) w
      ∀ r : Fin 6 → ℝ, ∑ j, q.term j x * r j =
        q.term (split k).1 x * r (split k).1 +
        (q.term (leftSlot k) x * r (leftSlot k) + q.term (rightSlot k) x * r (rightSlot k)) :=
  q.reduce_sum _ _ _ _ (slots k).1 (slots k).2.1 (slots k).2.2 (q.support k hz)

#print axioms support
#print axioms three_terms
end
end Bolza.Quasi.Surface.Layout
