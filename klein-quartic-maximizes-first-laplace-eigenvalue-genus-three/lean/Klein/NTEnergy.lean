import NTRadius
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : Calculus H} {g : ℝ} {model : Model μ ν c g}

namespace Charts
variable (d : Charts model)
def sectionOn (w : H) (a : Column.G) (z : ℂ) : Vec :=
  (WithLp.equiv 2 _).symm (d.lift w a z)

def densityAt (w : H) (a : Column.G) (z : ℂ) :=
  factor z ^ 2 * (‖partialLine false (d.sectionOn w a) z‖^2 +
    ‖partialLine true (d.sectionOn w a) z‖^2)

theorem first (a : Column.G) (ha : a ∈ Column.group) (z : ℂ) (b : Bool) :
    partialLine b (d.sectionOn model.f a) z = Tiles.Atlas.U a ha (partialD z b) := by
  have p : d.sectionOn model.f a = (Tiles.Atlas.U a ha) ∘ F := by
    ext t i : 2
    exact d.column a ha t i
  let u := ((Tiles.Atlas.U a ha).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have r := differentiate z b Jet.value (fun f => f.first b)
    (fun k l => Jet.first_line z k l b)
  rw [p]
  exact (u.hasFDerivAt.comp_hasDerivAt 0 r).deriv

theorem energy (a : Column.G) (ha : a ∈ Column.group) (z : ℂ) :
    d.densityAt model.f a z = Tiles.gradient z := by
  rw [densityAt,d.first a ha,d.first a ha,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  rfl

end Charts

structure MeasureData (d : Charts model) (t : TraceBanks c) where
  measure : Measure B
  finite : IsFiniteMeasure measure
  label : B → Fin 36
  arc : B → ℝ
  bounds : ∀ b, |arc b| ≤ 1
  lengths : ∀ i, measure.real {p | label p = i} = Tiles.Atlas.length (wallAt i)
  labels : Measurable label
  isometry : ∀ w : H,
    let h := fun p => d.densityAt w (tile (label p)).2 (pt (wallAt (label p)) (arc p))
    Integrable h measure ∧ ‖t.restriction w‖^2 = ∫ p, h p ∂measure

namespace MeasureData
variable {d : Charts model} {t : TraceBanks c} (m : MeasureData d t)

def coord (p : B) := pt (wallAt (m.label p)) (m.arc p)

theorem radius (p : B) : ‖m.coord p‖ ≤ 0.301 := pointRadius _ _ (m.bounds p)

theorem total : m.measure.real Set.univ = ∑ i : Fin 36, Tiles.Atlas.length (wallAt i) := by
  letI := m.finite
  let T (i : Fin 36) := {p | m.label p = i}
  have h : (⋃ i, T i) = Set.univ := by ext; simp [T]
  have dis : Pairwise (Function.onFun Disjoint T) := by
    intro i j h
    exact Set.disjoint_left.mpr (fun _ hi hj => h (hi.symm.trans hj))
  have ms : ∀ i, MeasurableSet (T i) := fun i => m.labels (measurableSet_singleton i)
  rw [← h,measureReal_iUnion_fintype dis ms]
  exact sum_congr rfl (fun i _ => m.lengths i)

theorem norm :
    Integrable (fun y => Tiles.gradient (m.coord y)) m.measure ∧
      ‖t.restriction model.f‖^2 = ∫ y, Tiles.gradient (m.coord y) ∂m.measure := by
  have h := m.isometry model.f
  have e (p : B) := d.energy _ (valid (m.label p) (mem_range.mpr (m.label p).isLt)).2.1 (m.coord p)
  dsimp only at h
  unfold coord at e
  simp_rw [e] at h
  exact h

#print axioms norm
#print axioms total
end MeasureData
end Glass
end
end Klein.Stability

