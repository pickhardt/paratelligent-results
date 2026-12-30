import NextError
import NextWord

/-! # The same component in two frames

A row transported by an arbitrary mirror word has two uses. It reads
the field in the canonical disk, and its change under reflection is
the signed error vector already used for the mirror bounds. -/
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
variable {d : ℕ}

structure Rows (t : Family) (e : Fin d → Fin 6 → Axes) where
  row : Word → Fin d → Axes
  value : ∀ g i z, (e i (label g)).raw t (place g z) = (row g i).raw t z
  error : ∀ g i, ∃ h : ℕ → ℝ, (∀ k, ‖h k‖ ≤ 1) ∧ ∀ w : ℂ,
    (row (g ++ [2]) i).raw t (Mirror.mobius (-star w)) -
      (row g i).raw t (Mirror.mobius w) =
      Mirror.vector (Mirror.offset t) t.entries.length h w

def rowsT : Rows .T axesT where
  row := rowT
  value g i z := (placeT g z i).trans (rowT_raw g i z).symm
  error g i := by
    obtain ⟨h,b,m⟩ := errorT g i
    exact ⟨h,b,fun w => by rw [rowT_raw,rowT_raw,m]⟩

def rowsU : Rows .U axesU where
  row := rowU
  value g i z := (placeU g z i).trans (rowU_raw g i z).symm
  error g i := by
    obtain ⟨h,b,m⟩ := errorU g i
    exact ⟨h,b,fun w => by rw [rowU_raw,rowU_raw,m]⟩

def rowsE : Rows .E axesE where
  row := rowE
  value g i z := (placeE g z i).trans (rowE_raw g i z).symm
  error g i := by
    obtain ⟨h,b,m⟩ := errorE g i
    exact ⟨h,b,fun w => by rw [rowE_raw,rowE_raw,m]⟩

#print axioms rowsT
#print axioms rowsU
#print axioms rowsE
end
end Bolza.Quasi.Surface.Layout
