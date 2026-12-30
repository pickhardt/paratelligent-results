import NextReflect
import NextGeometry

/-! # Mirror identities for all three trial spaces

The orientation proof and chart construction apply at every active
point of the closed triangle. The proof uses no numerical estimate on
the transition function. -/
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
variable {d : ℕ} {t : Family} {e : Fin d → Fin 6 → Axes}


def Matches (t : Family) (e : Fin d → Fin 6 → Axes) : Prop :=
  ∀ i k z, z ∈ Triangle.T → ∀ V : ℂ → ℂ,
    (∀ᶠ w in 𝓝 (0:ℂ), q.point (split k).1 (Tube.scaled p (q.grid.chart k z) w) = V w) →
    ∀ j, j = leftSlot k ∨ j = rightSlot k →
      q.grid.chart k z ∈ q.disk j '' Window.innerDisk →
      q.LocalMatch t (e i j) (q.grid.chart k z) j (fun w => (e i (split k).1).raw t (V w))

theorem matches_of_rows (r : Rows t e) : q.Matches t e := by
  intro i k z hz V v j adj a
  obtain ⟨g,u,el,er,ey,hu,hc⟩ := q.orient k hz j adj a
  have w : ∀ᶠ w in 𝓝 (0:ℂ), q.point (label g) (Tube.scaled p (q.loc g u) w) = V w := by
    rw [el,ey]
    exact v
  have b := q.reflect_at r i g hu hc V w
  rw [er,ey,el] at b
  exact b


theorem active_mirrors :
    q.Matches .T axesT ∧ q.Matches .U axesU ∧ q.Matches .E axesE :=
  ⟨q.matches_of_rows rowsT,q.matches_of_rows rowsU,q.matches_of_rows rowsE⟩

#print axioms matches_of_rows
#print axioms active_mirrors
end
end Bolza.Quasi.Surface.Layout
