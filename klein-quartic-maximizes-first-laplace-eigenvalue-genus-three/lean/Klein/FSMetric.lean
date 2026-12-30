import FSCompare
import FSGlobal

/-! A distance criterion for the deformed metric.

The only comparison with the glued surface is its local two-point
distortion in the normalized reference disks. This determines the
Hausdorff area measure up to a universal dimensional scalar and
determines the energy of each pulled-back smooth function.
-/
namespace Klein.Hexagonal.Stretch
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open _root_.Metric
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open scoped ComplexConjugate Topology
variable {u : UpperUniformization} {g : ℝ} {X : Type} [MetricSpace X]
  {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

theorem proportional {e : KleinCurve ≃ₜ X} (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)
    (hw : smooth u w) (tan : ∀ x, Tangent (adapt s w sm e x)) :
    Proportional u m w e := by
  borelize X
  letI : CompactSpace KleinCurve := Projectivization.compact
  letI : CompactSpace X := e.compactSpace
  letI : IsFiniteMeasure (frames u m w) :=
    scaled_finite μ ((read_continuous hw).comp (cont_place u)) hm
  letI : IsFiniteMeasure (volumeOn u m w) := by unfold volumeOn; infer_instance
  obtain ⟨r,p,hr⟩ := plane
  refine ⟨r,p,?_⟩
  ext T hT
  have h (k : ℝ≥0) (l : 1 < (k : ℝ)) :
      Within ((k:ℝ≥0∞)^4) (Measure.map e (volumeOn u m w) T)
        ((r • μH[2] : Measure X) T) :=
    globalize _ _ (e.continuous.comp (cont_place u)) (e.surjective.comp (onto u))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (fun x => compare_local hm sm hw hr x (tan x) l) T hT
  exact le_antisymm (limit_le fun k l => (h k l).1) (limit_le fun k l => (h k l).2)

theorem metric_upper {e : KleinCurve ≃ₜ X} (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)
    (hw : smooth u w) (total : (volumeOn u m w).real univ = 8 * Real.pi)
    (tan : ∀ x, Tangent (adapt s w sm e x)) : first X ≤ eigen s m w :=
  upper hm sm hw total tan (proportional hm sm hw tan)

open MetricComparison CellComparison QuadraticComparison
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Matched (a : Data E (objective basepoint)) (h : E) (p : Marking)
    (r : ‖h‖ ≤ 0.065) : Prop :=
  ∃ (c : Solution a h) (e : KleinCurve ≃ₜ Glued p),
    ∀ x, Tangent (adapt a.scalar c.w (small a h r) e x)

theorem matched_upper {a : Data E (objective basepoint)} {h : E} {p : Marking}
    {r : ‖h‖ ≤ 0.065} (d : Matched a h p r) : Upper a h (objective (forget p)) := by
  obtain ⟨c,e,tan⟩ := d
  exact ⟨c,metric_upper (a.use.harmonic.continuous h) (small a h r) c.regular c.total tan⟩

#print axioms proportional
#print axioms metric_upper
#print axioms matched_upper
end
end Klein.Hexagonal.Stretch
