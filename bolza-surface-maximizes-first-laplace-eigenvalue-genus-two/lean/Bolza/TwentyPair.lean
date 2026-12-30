import TwentySmooth

/-! # A local reduction of the six weights

For each disk missing the point, its weight vanishes throughout a
neighborhood of the point. Intersecting these neighborhoods makes the
reduction valid simultaneously for every choice of summands.
-/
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

def term (j : Fin 6) (y : X) := capped (‖q.point j y‖^2)

theorem reduce_sum (y : X) (b c d : Fin 6) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (cover : ∀ j, y ∈ q.disk j '' Window.innerDisk → j = b ∨ j = c ∨ j = d) :
    ∀ᶠ w in 𝓝 (0:ℂ), let x := Tube.scaled p y w
      ∀ r : Fin 6 → ℝ, ∑ j, q.term j x * r j =
        q.term b x * r b + (q.term c x * r c + q.term d x * r d) := by
  let s : Finset (Fin 6) := {b,c,d}
  have vanish (j : Fin 6) : ∀ᶠ w in 𝓝 (0:ℂ), j ∉ s → q.term j (Tube.scaled p y w) = 0 := by
    by_cases hj : j ∈ s
    · exact Eventually.of_forall fun _ h => False.elim (h hj)
    have out : y ∉ q.disk j '' Window.innerDisk := by
      intro h
      exact hj (by simpa only [s,Finset.mem_insert,Finset.mem_singleton] using cover j h)
    have cont : ContinuousOn (q.disk j) (Metric.ball (0:ℂ) 1) :=
      (Frame.cont_word (f:=q.mirrors) q.lift centered charts (Flag.head j)).comp_continuousOn
        (charts q.center).cont
    filter_upwards [Window.outside _ cont centered charts out] with w hw
    exact fun _ => hw
  filter_upwards [eventually_all.mpr vanish] with w hw
  intro x r
  calc
    _ = ∑ j ∈ s, q.term j x * r j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j _ hj
      exact mul_eq_zero_of_left (hw j hj) _
    _ = _ := by simp [s,bc,bd,cd]

#print axioms reduce_sum
end
end Bolza.Quasi.Surface.Layout
