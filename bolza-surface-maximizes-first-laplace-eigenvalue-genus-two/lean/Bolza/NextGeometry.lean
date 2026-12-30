import NextWord
import NextActive
import NextAlign

/-! # Put every active pair into the circular-mirror frame -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
open Mirrors.Flag

theorem orient (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T)
    (j : Fin 6) (adj : j = leftSlot k ∨ j = rightSlot k)
    (a : q.grid.chart k z ∈ q.disk j '' Window.innerDisk) :
    ∃ (g : Word) (u : ℂ), label g = (split k).1 ∧ label (g ++ [2]) = j ∧
      q.loc g u = q.grid.chart k z ∧ ‖u‖^2 ≤ 0.17 ∧ ‖circle u‖^2 ≤ 0.23 := by
  have b : ‖Triangle.cpx z‖^2 ≤ 0.17 := by
    rw [Triangle.radius]
    exact Triangle.bound17 hz
  have c := q.active k hz j a
  rcases adj with rfl|rfl
  · exact ⟨word k, Triangle.cpx z,(same_label k).1,rfl,rfl,b,c.1 rfl⟩
  · refine ⟨word k ++ List.replicate 7 1, spin (Triangle.cpx z),
      (same_label k).2,?_,?_,by rwa [norm_spin],c.2 rfl⟩
    · rw [List.append_assoc]
      rfl
    · exact q.loc_rot k (by nlinarith)

#print axioms orient
end
end Bolza.Quasi.Surface.Layout
