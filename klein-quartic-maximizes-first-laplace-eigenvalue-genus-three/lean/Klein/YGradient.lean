import YVector

/-! # Centered jets of gradients
The disk density equals two at the center and its differential vanishes.
Thus the two gradient components carry a factor one half and the four
Hessian components a factor one quarter. -/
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

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)
open Gauge
namespace WeakJet

def centeredMode (n : ℕ) (x : Faces) : ℂ → ℝ :=
  diskRead u (s.spectrum.f n) ∘ centerChart s x

def gradientJet (n : ℕ) (x : Faces) : Flow :=
  let f := centeredMode s n x
  ⟨fderiv ℝ f 0 1 / 2, fderiv ℝ f 0 Complex.I / 2,
    secondAt f 0 1 1 / 4, secondAt f 0 1 Complex.I / 4,
    secondAt f 0 Complex.I 1 / 4, secondAt f 0 Complex.I Complex.I / 4⟩

theorem mixed_equal (n : ℕ) (x : Faces) :
    (gradientJet s n x).xy = (gradientJet s n x).yx := by
  have h := (s.spectrum.smooth n).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (frame_domain s x)))
  have c : ContDiffAt ℝ 2 (centeredMode s n x) 0 := h.comp 0 (centerChart_smooth s x)
  simp only [gradientJet,second_symm c 1 Complex.I]

theorem strain_gradient (n : ℕ) (x : Faces) :
    strain (gradientJet s n x) = scalarStrain s (s.spectrum.f n) x := by
  rw [strain,← mixed_equal]
  apply Complex.ext <;> simp only [gradientJet,centeredMode,scalarStrain,centerStrain] <;> ring

#print axioms strain_gradient
end WeakJet
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
