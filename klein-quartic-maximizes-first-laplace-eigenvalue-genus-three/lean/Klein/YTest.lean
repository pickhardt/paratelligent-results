import YLocalChart
import YLocalHess
import YChristoffel
import YRestricted

/-! # All smooth scalar Hessians pair to zero against the fixed shear

The two differentiations take place on an actual centered disk. The
metric identity determines the mixed acceleration. It cancels the
Christoffel term when taking the derivative along the closed direction. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

open Symmetry.Projective ComplexColumn
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

def scalarStrain (f : KleinCurve → ℝ) (x : Faces) : ℂ :=
  centerStrain (diskRead u f ∘ centerChart s x)

theorem frame_domain (x : Faces) :
    ‖centerChart s x 0‖ < 1 := by
  rw [centerChart_0]
  exact place_in _ x.2.property.1

theorem hessian_change {f : KleinCurve → ℝ}
    (d : ContDiffOn ℝ 2 (diskRead u f) (ball 0 1)) :
    HasMixedEntry u g (diskRead u f ∘ tube.F) (scalarStrain s f) := by
  filter_upwards [rectangle_ae g,centered s] with p hp h
  obtain ⟨φ,t,z,l,dx,cr,scale⟩ := h
  let a := (halfBand u g).fixed.axes p
  let x := shearChart u p
  have he : (a.sign * Complex.I : ℂ) = Complex.I ∨
      (a.sign * Complex.I : ℂ) = -Complex.I := by
    have q : a.sign = 1 ∨ a.sign = -1 := sq_eq_one_iff.mp a.orientation
    rcases q with q|q <;> simp [q]
  have m := center_mixed hp t z _ cr he scale
  have dy : fderiv ℝ φ p sy = a.sign • (Complex.I * fderiv ℝ φ p sx) := by
    rw [cr.self_of_nhds,Complex.real_smul,mul_assoc]
  have c := centerChart_smooth s x
  have i := frame_domain s x
  have r := (d.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr i))).comp 0 c
  refine center_strain hp t z r ?_ a dx dy m
  have w : ‖centerChart s x (φ p)‖ < 1 := by rw [z]; exact i
  have ct : ContinuousAt (centerChart s x) (φ p) := by rw [z]; exact c.continuousAt
  filter_upwards [l,(ct.comp t.continuousAt).norm.eventually (gt_mem_nhds w)] with v hv j
  exact Broken.period u f _ _ (tube.inside v) j hv

theorem test_zero {f : KleinCurve → ℝ}
    (d : ContDiffOn ℝ 2 (diskRead u f) (ball 0 1)) :
    productL μ (fixedShear s).m (scalarStrain s f) = 0 := by
  have c : ContDiff ℝ 2 (diskRead u f ∘ tube.F) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (d.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (tube.inside x)))).comp x tube.smooth.contDiffAt
  have k : Seam (collar g) (diskRead u f ∘ tube.F) := by
    intro r hr
    filter_upwards [tube.wrap r hr] with x hx
    exact Broken.period u f _ _ (tube.inside _) (tube.inside _) hx
  exact (shear_annihilates s c k (hessian_change s d)).2

#print axioms test_zero
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
