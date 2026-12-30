import QVConstant
import QVExtend

/-! The six complex coefficients on one fiber determine every field.
The argument uses neither a dimension formula nor a residue identity. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open Finset
namespace CyclicCover
open MeasureTheory ComplexTest

theorem determine (H : Triple → ℂ) (s : ConeSection Cone 2 H) (C : ℝ)
    (b : Bounded H C) (w : ℂ) (hw : w^7=1) (ne : w ≠ 1)
    (h : ∀ j : Fin 6, coefficient H w j.castSucc 1 = 0) :
    ∀ p, Cone p → H p=0 := by
  apply all_points H s
  intro u y z t
  apply moment_zero H w hw ne y z t.first t.last
  intro j
  rw [evaluate H w hw ne j t,constant H s C b w hw ne j u t.a t.b]
  refine Fin.lastCases ?_ h j
  exact absent H s C b w hw ne

theorem dimension {S : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
    {μ : Measure S} {d : Trivialization μ} (b : Disks d) (m : Meets b) :
    FiniteDimensional ℝ (harmonicSpace d) ∧ Module.finrank ℝ (harmonicSpace d) ≤ 12 := by
  obtain ⟨w,hw,ne⟩ := seventh_exists
  apply rank b w
  intro q h
  obtain ⟨C,e⟩ := estimate b m q
  exact b.detect m q (determine _ (b.section_on_cone m q) C e w hw ne
    (fun j => congrFun h j))

#print axioms dimension
end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
