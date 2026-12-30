import TwentyMatch
import TwentyNeighbors
import TwentyReturn
import TwentyReachSharp
import TwentyExclude

/-! # Only the primary disk and its two immediate neighbors can contribute

A lift of an overlapping center can be chosen with norm at most 0.76.
The half-turn and the circular reflection identify all such lifts.
The sector inequalities leave just the two indicated nonzero ones. -/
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

theorem three_centers (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T)
    (j : Fin 6) (a : q.grid.chart k z ∈ q.disk j '' Window.innerDisk) :
    q.disk j 0 = q.mirrors.act (Flag.word k) q.center ∨
    q.disk j 0 = q.mirrors.act (Flag.word k) (p q.center (Triangle.a : ℂ)) ∨
    q.disk j 0 = q.mirrors.act (Flag.word k) (p q.center (spin^[7] (Triangle.a : ℂ))) := by
  obtain ⟨w,hw,eq⟩ := a
  obtain ⟨t,ht,e,member⟩ := Frame.across (f:=q.mirrors) q.lift centered
    (Flag.word k) (Flag.head j) (Triangle.cpx z) w (Window.mem_inner.mp hw) eq.symm
  obtain ⟨v,hv,r,b⟩ := reach_sharp centered q.center (Triangle.cpx z) t
    (by rw [Triangle.radius]; exact Triangle.bound17 hz) ht
  rw [← r] at member e
  have d : q.disk j 0 = q.mirrors.act (Flag.word k) (p q.center v) := by
    rw [disk,Function.comp_apply,centered.center,e]
  rcases Frame.neighbors (f:=q.mirrors) q.lift centered q.lengths hv member with c|⟨i,c⟩
  · left
    rwa [c,centered.center] at d
  · rw [c] at d b
    rcases exclude hz i b with rfl|rfl
    · exact Or.inr (Or.inl d)
    · exact Or.inr (Or.inr d)

#print axioms three_centers
end
end Bolza.Quasi.Surface.Layout
