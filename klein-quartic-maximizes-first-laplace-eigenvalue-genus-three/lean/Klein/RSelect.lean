import QGMove

/-! Equivariant choice of centered disks on a cut surface. Normalize
the center to the distinguished face, take its disk and then transport
the entire disk back. No compatibility on the discarded disks is needed.
Measure preservation and continuity of the chamber moves transport
the polar integral inequality. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Projective ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27000

variable {S B H : Type} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : ℝ} (a : Triangulation H μ ν g)

attribute [local instance] Atlas.Chamber.measurable

section
omit [TopologicalSpace S]

def label (x : S) : Symmetry.G := (a.chamber.cut x).1

def basePoint (x : S) : S := a.chamber.cut.symm (0,(a.chamber.cut x).2)

theorem label_base (x : S) : a.label (a.basePoint x) = 0 := by
  simp [label,basePoint]

theorem base_base (x : S) : a.basePoint (a.basePoint x) = a.basePoint x := by
  simp [basePoint]

theorem rebuild (x : S) : a.move slides (a.label x) (a.basePoint x) = x := by
  apply a.chamber.cut.injective
  rw [move,a.chamber.action_at,basePoint,MeasurableEquiv.apply_symm_apply]
  have e := (relative (a.label x)).symm_apply_apply (a.label x)
  rw [unit] at e
  exact Prod.ext e rfl

theorem base_move (k : Symmetry.G) (x : S) : a.basePoint (a.move slides k x) = a.basePoint x := by
  rw [basePoint,move,a.chamber.action_at]
  rfl

theorem label_move (k : Symmetry.G) (x : S) :
    a.label (a.move slides k x) = (relative k).symm (a.label x) := by
  rw [label,move,a.chamber.action_at]
  rfl

theorem label_times (k : Symmetry.G) (x : S) :
    (item k).times (item (a.label x)) = item (a.label (a.move slides k x)) := by
  rw [a.label_move]
  have e := times_relative k ((relative k).symm (a.label x))
  rwa [Equiv.apply_symm_apply] at e

theorem move_label (k : Symmetry.G) (x y : S) :
    a.move slides (a.label (a.move slides k x)) y =
      a.move slides k (a.move slides (a.label x) y) :=
  a.move_times _ _ _ (a.label_times k x) y

end

variable (d : DiskAtlas μ) (c : ∀ k : Symmetry.G, Continuous (a.move slides k))

def liftedAtlas : DiskAtlas μ where
  pt x z := a.move slides (a.label x) (d.pt (a.basePoint x) z)
  center x := by rw [d.center,a.rebuild]
  polar x h ch nh := by
    obtain ⟨i,e⟩ := d.polar (a.basePoint x) (fun y => h (a.move slides (a.label x) y))
      (ch.comp (c _)) (fun _ => nh _)
    exact ⟨i,e.trans_eq ((a.iso slides (a.label x)).integral_comp' h)⟩

theorem lifted_move (k : Symmetry.G) (x : S) (z : ℂ) :
    (a.liftedAtlas d c).pt (a.move slides k x) z =
      a.move slides k ((a.liftedAtlas d c).pt x z) := by
  simp only [liftedAtlas,a.base_move,a.move_label]

theorem lifted_base (x : S) (z : ℂ) :
    (a.liftedAtlas d c).pt (a.basePoint x) z = d.pt (a.basePoint x) z := by
  simp only [liftedAtlas,a.base_base,a.label_base,a.move_one]

#print axioms liftedAtlas
#print axioms lifted_move
#print axioms lifted_base
end
end Klein.Stability.Tiles.Triangulation
