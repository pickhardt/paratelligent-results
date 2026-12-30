import WAreaColumns

/-! # Unnormalized coefficients on selected disks

The raw field needs the selected row only almost everywhere. On the
evaluation disk the analytic extension of the original polynomial can
differ from the row selected at the new point. This theorem takes care
of that change of row. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Mirrors Tube QCenter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {p : X → ℂ → X}
    {o : X} {f : Frame (Surface.area ν)} {a : X → ℂ → ℂ} {raw : L (A ν)}

structure Selected (p : X → ℂ → X) (o : X) (f : Frame (Surface.area ν))
    (raw : L (A ν)) where
  column : DiskColumn p o f
  frames : MirrorRows f column.piece
  primary : ∀ᵐ x ∂A ν, ∃ (i : Fin 6) (b : ℂ), ‖b‖^2 ≤ 0.17 ∧
    diskPoint p o f i b = x ∧ raw x = column.piece i b

namespace Selected
variable (u : Selected p o f raw)

def chartRows (sys : PeriodDisk.BolzaSystole p) (ph : PhaseAtlas p a) :
    ChartRows p o f a raw where
  piece := u.column.piece
  frames := u.frames
  primary := u.primary
  extend i b hb :=
    let q := u.column.primary i hb
    ⟨u.column.polynomial i b,q.1,q.2,fun _ hz _ hw e => u.column.extend sys ph i hb hz hw e⟩

variable [TopologicalSpace X] (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (c : Centered p) (sys : PeriodDisk.BolzaSystole p)
    (charts : ∀ x, Disk.Chart ν (p x)) (ph : PhaseAtlas p a)
include u h c sys charts ph

theorem nearby : Nearby p a raw :=
  (u.chartRows sys ph).nearby h c sys charts

theorem projected [IsProbabilityMeasure ν] {d : Operator (A ν)}
    (unit : ∀ x z, ‖a x z‖ = 1) (reg : Regular d p a) (b : Blend d raw) :
    ∀ᵐ x ∂A ν, ‖d.project raw x - raw x‖ ≤ diskConstant * (budget + δ) :=
  disk_error charts sys.embedded unit reg (u.nearby h c sys charts ph) b

#print axioms chartRows
#print axioms nearby
#print axioms projected
end Selected
end
end Bolza.Quasi.Weight
