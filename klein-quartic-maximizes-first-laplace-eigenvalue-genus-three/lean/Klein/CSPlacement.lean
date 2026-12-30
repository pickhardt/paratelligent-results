import CSAdjoint
import CSFinite
import ZFactor
import ZTrial

/-! # Identification with a deformed quartic

For almost every chamber point, use a radial chart in the metric space and
a differentiable change from these coordinates to the centered reference
disk. Its derivative is specified on vectors, independently of all tests.
The scale of the Hausdorff area need not be fixed in advance.
-/
namespace Klein.Hexagonal
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open _root_.Metric
open scoped Topology NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 38000
variable {u : UpperUniformization} {g : ℝ}
  {X : Type} [MetricSpace X] {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

structure CenteredTransfer (s : ScalarInputs u g) (m : Faces → ℂ) (w : KleinCurve → ℝ)
    (e : KleinCurve ≃ₜ X) (x : Faces) where
  φ : ℂ → X
  normal : Radial (e (u.placeMap x)) φ
  η : ℂ → ℂ
  center : η 0 = 0
  A : ℂ →L[ℝ] ℂ
  deriv : HasFDerivAt η A 0
  frame : ∀ z, 2 * A z = Coframe.dual (Real.exp (w (u.placeMap x))) (m x) z
  germ : ∀ᶠ z in 𝓝 (0:ℂ), e.symm (φ z) = u.p (upperPoint (centerChart s x (η z)))

structure Placement (s : ScalarInputs u g) (m : Faces → ℂ) (w : KleinCurve → ℝ)
    (X : Type) [MetricSpace X] where
  e : KleinCurve ≃ₜ X
  factor : ℝ≥0
  positive : 0 < (factor : ℝ)
  area : letI := borel X
         letI : BorelSpace X := ⟨rfl⟩
         Measure.map e (volumeOn u m w) = factor • (μH[2] : Measure X)
  lip : ∀ f, smooth u f → ∃ K : ℝ≥0, LipschitzWith K (f ∘ e.symm)
  normal : ∀ᵐ x ∂frames u m w, Nonempty (CenteredTransfer s m w e x)

theorem CenteredTransfer.change {e : KleinCurve ≃ₜ X} {x : Faces}
    (a : CenteredTransfer s m w e x)
    {f : KleinCurve → ℝ} (hf : smooth u f) :
    slope (f ∘ e.symm) (e (u.placeMap x)) = ‖grad s m w f x‖ := by
  let v := diskRead u f ∘ centerChart s x
  have i := mem_ball_zero_iff.mpr (chart_in s x (z:=0) (by simp))
  have d : DifferentiableAt ℝ v 0 :=
    ((hf.contDiffAt (isOpen_ball.mem_nhds i)).comp 0
      (centerChart_smooth s x)).differentiableAt (by norm_num)
  have t : HasFDerivAt ((f ∘ e.symm) ∘ a.φ) ((fderiv ℝ v 0).comp a.A) 0 := by
    have j : HasFDerivAt v (fderiv ℝ v 0) (a.η 0) := by rw [a.center]; exact d.hasFDerivAt
    apply (j.comp 0 a.deriv).congr_of_eventuallyEq
    filter_upwards [a.germ] with z hz
    exact congrArg f hz
  rw [a.normal.slope_eq t]
  exact norm_chain _ _ _ _ a.frame

namespace Placement
variable (b : Placement s m w X)
include b

theorem compact : CompactSpace X := by
  letI : CompactSpace KleinCurve := Projectivization.compact
  exact b.e.compactSpace

theorem integral [MeasurableSpace X] [BorelSpace X] {q : X → ℝ} (hq : Measurable q) :
    (∫ y, q (b.e y) ∂volumeOn u m w) =
      (b.factor : ℝ) * ∫ z, q z ∂μH[2] := by
  borelize X
  have e := b.area
  rw [← integral_map b.e.continuous.measurable.aemeasurable hq.aestronglyMeasurable, e,
    integral_smul_nnreal_measure]
  rfl

theorem total [MeasurableSpace X] [BorelSpace X]
    (a : (volumeOn u m w).real univ = 8 * Real.pi) :
    0 < (μH[2] : Measure X).real univ := by
  have t := b.integral (q := fun _ => 1) measurable_const
  rw [integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,a] at t
  exact pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ) < 8) Real.pi_pos).trans_eq t) b.positive.le

theorem finite [MeasurableSpace X] [BorelSpace X]
    (a : (volumeOn u m w).real univ = 8 * Real.pi) : IsFiniteMeasure (μH[2] : Measure X) := by
  have t := b.total a
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  intro bad
  rw [measureReal_def,bad,ENNReal.toReal_top] at t
  exact lt_irrefl _ t

#print axioms CenteredTransfer.change
#print axioms finite
end Placement
end
end Klein.Hexagonal
