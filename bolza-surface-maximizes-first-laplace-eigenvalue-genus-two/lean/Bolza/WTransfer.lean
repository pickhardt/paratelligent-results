import WModel

/-! # The projected basis and the comparison interface -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
namespace Quadratics
variable (m : Quadratics q b) (c : Tube.Centered p) (patch : Patches q)

include c patch in
theorem corrected_law : WeightLaw b m.corrected := by
  have r : ∀ᵐ x ∂area ν, ∀ i, m.v i x = m.corrected i x :=
    ae_all_iff.mpr (fun i => (m.bound i).rep)
  have h := Weight.normalized_move q.orbit.mirrors.g q.orbit.mirrors.mp (factor (q:=q) b)
    (b.weight_measurable c patch.meas) (factor_norm (q:=q) b) m.d (coefficient m.raw)
    (fun i => m.stable i _) m.raw_law
  intro i
  filter_upwards [r,(q.orbit.mirrors.mp i).quasiMeasurePreserving.ae r,h i] with x h₁ h₂ e
  intro j
  rw [← h₂ j,← funext h₁]
  exact e j

omit [CompactSpace X] in
theorem close (i : Fin 3) : ‖m.corrected i - m.raw i‖ ≤ allowance.q :=
  (m.bound i).close

omit [CompactSpace X] in
theorem close_numeric (i : Fin 3) : ‖m.corrected i - m.raw i‖ ≤ 0.00000027 :=
  (m.bound i).close.trans (Weight.loss_upper Cub.actual.norms.2.2.1)

omit [CompactSpace X] in
theorem rep (i : Fin 3) : (m.v i : X → ℂ) =ᵐ[area ν] m.corrected i := (m.bound i).rep

omit [CompactSpace X] in
theorem harmonic (i : Fin 3) : m.v i ∈ m.d.harmonic :=
  Weight.unit_mem m.d _

omit [CompactSpace X] in
theorem mass (i : Fin 3) : (∫ x, ‖m.corrected i x‖^2 ∂area ν) = 1 := by
  rw [← Weight.mass (m.rep i),(m.bound i).norm,one_pow]

include c patch in
theorem orthonormal : Orthonormal ℂ m.v :=
  weight_orthonormal q b m.corrected (m.corrected_law c patch) m.mass m.v m.rep

def weights : WeightData q b :=
  ⟨m.raw,m.corrected,m.base,m.law,m.corrected_law c patch,m.close⟩

def companions (s : SectorScalars q) (l : SixDisks q) : Companions (q.scalar c b.iso) :=
  patch.companions c b s l (m.weights c patch)

#print axioms corrected_law
#print axioms close_numeric
#print axioms orthonormal
#print axioms companions
end Quadratics
end
end Bolza.Quasi.Surface
