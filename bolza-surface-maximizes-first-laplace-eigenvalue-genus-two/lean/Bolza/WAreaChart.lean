import WAreaPosition
import WAtlas

/-! # Comparing the raw representative across a change of tile

Each selected polynomial extends through its original disk. When the
selected disk changes inside the radius used for holomorphic evaluation,
the two central lifts give the required mirror. No assumption that the
disks coincide throughout the evaluation ball enters the proof. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X} {o : X}
    {f : Frame (Surface.area ν)} {a : X → ℂ → ℂ} {raw : L (A ν)}

/-- The polynomial formula is local to a single chart. The mirror rule
compares the indexing and tangent conventions used by the two charts. -/
structure ChartRows (p : X → ℂ → X) (o : X) (f : Frame (Surface.area ν))
    (a : X → ℂ → ℂ) (raw : L (A ν)) where
  piece : Fin 6 → ℂ → ℂ
  frames : MirrorRows f piece
  primary : ∀ᵐ x ∂A ν, ∃ (i : Fin 6) (b : ℂ), ‖b‖^2 ≤ 0.17 ∧
    diskPoint p o f i b = x ∧ raw x = piece i b
  extend : ∀ (i : Fin 6) (b : ℂ), ‖b‖^2 ≤ 0.17 →
    ∃ P : ℂ → ℂ, LocalPolynomial P ∧ piece i b = star (P 0) ∧
    ∀ z ∈ ball (0:ℂ) diskRadius, ∀ w : ℂ, ‖w‖^2 < 0.23 →
      diskPoint p o f i w = p (diskPoint p o f i b) z →
      piece i w = express (a (diskPoint p o f i b) z) z (P z)

namespace ChartRows
variable (data : ChartRows p o f a raw)
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (c : Tube.Centered p) (sys : PeriodDisk.BolzaSystole p)
    (charts : ∀ x, Disk.Chart ν (p x))
include data h c sys charts

omit [IsProbabilityMeasure ν] in
theorem nearby : Nearby p a raw := by
  filter_upwards [data.primary] with x hx
  obtain ⟨i,b,hb,rfl,e⟩ := hx
  obtain ⟨P,poly,val,ext⟩ := data.extend i b hb
  refine ⟨P,poly,e.trans val,?_⟩
  filter_upwards [(charts (diskPoint p o f i b)).disk_ae (sys.embedded _) data.primary,
    ae_restrict_mem measurableSet_ball] with z hz hsmall
  obtain ⟨w,hw,eq⟩ := disk_stays h c i hb (ball_subset_closedBall hsmall)
  obtain ⟨j,y,hy,ey,rawY⟩ := hz
  rw [← ext z hsmall w hw eq,rawY]
  exact data.frames.aligned h c sys hw.le (hy.trans (by norm_num)) (eq.trans ey.symm)

theorem projected {d : Operator (A ν)}
    (unit : ∀ x z, ‖a x z‖ = 1) (reg : Regular d p a) (u : Blend d raw) :
    ∀ᵐ x ∂A ν, ‖d.project raw x - raw x‖ ≤ diskConstant * (budget + δ) :=
  disk_error charts sys.embedded unit reg (data.nearby h c sys charts) u

#print axioms nearby
#print axioms projected
end ChartRows
end
end Bolza.Quasi.Weight
