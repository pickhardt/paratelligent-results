import HWeightColumn
import HWeightRaw
import WModel

/-! The unnormalized coefficients agree almost everywhere on each
of the 96 triangle charts with the selected row of its six-disk
extension. The local comparison and blend use these same rows. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Moment Weight Filter Metric Topology Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
variable (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

theorem coefficient_piece (i : Fin 3) (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      coefficient (q.rawWeights m) i (q.grid.chart k z) =
        (q.rowColumn i).piece (Flag.split k).1 (diskSpin (Flag.split k).2 (Triangle.cpx z)) := by
  have e : ∀ᵐ x ∂(area ν).restrict (q.grid.tile k),
      coefficient (q.rawWeights m) i x = Cub.actual.q • (q.rawWeights m i x) :=
    ae_restrict_of_ae (Weight.undivide_ae _ _)
  let C : Triangle.Plane → X := q.grid.chart k
  have ch : MeasurePreserving C (Triangle.area Triangle.P Triangle.Q)
      ((area ν).restrict (q.grid.tile k)) := q.grid.maps k
  filter_upwards [ch.quasiMeasurePreserving.ae e,q.rawWeights_on m k,
    interior_triangle] with z hz h a
  have pos : 0 < Cub.actual.q := by linarith only [Cub.actual.norms.2.2.1]
  have n : (Cub.actual.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  change coefficient (q.rawWeights m) i (q.grid.chart k z) = Cub.actual.q • (q.rawWeights m i (q.grid.chart k z)) at hz
  rw [hz,Complex.real_smul,h i,weightCode,mul_div_cancel₀ _ n,q.column_piece]
  exact congrFun (q.weight_split k _ (triangle_radius (interior_subset a))) i

def selected (i : Fin 3) :
    Weight.Selected p q.center q.mirrors (coefficient (q.rawWeights m) i) where
  column := q.rowColumn i
  frames := q.column_mirror i
  primary := by
    apply q.transfer
    intro k
    filter_upwards [q.coefficient_piece m i k,interior_triangle] with z h a
    have hz := interior_subset a
    refine ⟨(Flag.split k).1,diskSpin (Flag.split k).2 (Triangle.cpx z),?_,?_,h⟩
    · rw [norm_diskSpin,Triangle.radius]
      exact Triangle.bound17 hz
    · rw [Weight.diskPoint,← tail_diskSpin (f:=q.mirrors) q.lift _ (triangle_radius hz),
        ← Frame.act_append]
      rfl

theorem selected_piece (i : Fin 3) (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      coefficient (q.rawWeights m) i (q.grid.chart k z) =
        (q.selected m i).column.piece (Flag.split k).1 (diskSpin (Flag.split k).2 (Triangle.cpx z)) :=
  q.coefficient_piece m i k

#print axioms selected
#print axioms selected_piece
end
end Bolza.Quasi.Surface.Layout
