import CSLipschitz
import CSPlacement
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A placement from coordinate maps alone

The smooth-test estimate used in Placement follows from locally Lipschitz
lifts into the reference disk. It does not require any uniform radius or
common Lipschitz constant for the lifts.
-/
namespace Klein.Hexagonal
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open scoped Topology NNReal
open _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 36000
variable {u : UpperUniformization} {g : ℝ}
  {X : Type} [MetricSpace X] {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

def DiskLifts (u : UpperUniformization) (e : KleinCurve ≃ₜ X) :=
  ∀ x : X, ∃ (γ : X → ℂ) (K : ℝ≥0) (V : Set X), V ∈ 𝓝 x ∧ LipschitzOnWith K γ V ∧
    ‖γ x‖ < 1 ∧ ∀ y ∈ V, e.symm y = u.p (upperPoint (γ y))

theorem DiskLifts.lip {e : KleinCurve ≃ₜ X} (a : DiskLifts u e)
    (f : KleinCurve → ℝ) (hf : smooth u f) : ∃ K : ℝ≥0, LipschitzWith K (f ∘ e.symm) := by
  letI : CompactSpace KleinCurve := Projectivization.compact
  letI : CompactSpace X := e.compactSpace
  apply global_lipschitz
  intro x
  obtain ⟨γ,K,V,hV,k,i,t⟩ := a x
  have reg : ContDiffAt ℝ 1 (diskRead u f) (γ x) :=
    (hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr i))).of_le (by norm_num)
  obtain ⟨L,U,hU,l⟩ := reg.exists_lipschitzOnWith
  refine ⟨L*K,V ∩ γ ⁻¹' U,inter_mem hV ((k.continuousOn.continuousAt hV) hU),?_⟩
  have z : LipschitzOnWith (L*K) (diskRead u f ∘ γ) (V ∩ γ ⁻¹' U) :=
    l.comp (k.mono inter_subset_left) ((mapsTo_preimage γ U).mono_left inter_subset_right)
  intro y hy r hr
  simp only [Function.comp_apply,t y hy.1,t r hr.1]
  exact z hy hr

structure LocalGeometry (s : ScalarInputs u g) (m : Faces → ℂ) (w : KleinCurve → ℝ)
    (X : Type) [MetricSpace X] where
  e : KleinCurve ≃ₜ X
  factor : ℝ≥0
  positive : 0 < (factor : ℝ)
  area : letI := borel X
         letI : BorelSpace X := ⟨rfl⟩
         Measure.map e (volumeOn u m w) = factor • (μH[2] : Measure X)
  lifts : DiskLifts u e
  normal : ∀ᵐ x ∂frames u m w, Nonempty (CenteredTransfer s m w e x)

def LocalGeometry.placement (a : LocalGeometry s m w X) : Placement s m w X :=
  ⟨a.e,a.factor,a.positive,a.area,a.lifts.lip,a.normal⟩

#print axioms LocalGeometry.placement
end
end Klein.Hexagonal
