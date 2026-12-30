import ZEnergy

/-! # Classical weak spectral data for a deformed metric -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

open Symmetry.Canonical ComplexColumn Symmetry.Projective Hurwitz DeckFrame
namespace Changed
variable {u : UpperUniformization} {g : ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable (s : ScalarInputs u g) (m : Faces → ℂ) (w : KleinCurve → ℝ)

/-- A complete, ordered scalar spectrum with positive second level.
There is no prescription of the constant representative or of the
Rayleigh quotient of any trial. -/
structure Modes where
  basis : HilbertBasis ℕ ℝ (RealL2 (volumeOn u m w))
  levels : ℕ → ℝ
  positive : 0 < levels 1
  ordered : Monotone levels
  rep : ℕ → KleinCurve → ℝ
  reads : ∀ i, basis i =ᵐ[volumeOn u m w] rep i
  regular : ∀ i, smooth u (rep i)
  weak : ∀ i f, smooth u f →
    (∫ x, ⟪grad s m w (rep i) x, grad s m w f x⟫ ∂frames u m w) =
    levels i * (∫ y, rep i y * f y ∂volumeOn u m w)

namespace Modes
variable {s m w} (a : Modes s m w) (hm : Continuous m)
    (sm : ∀ x, ‖m x‖ < 1) (hw : smooth u w)

def basisData : WeakBasis (volumeOn u m w) (frames u m w) (smooth u)
    (grad s m w) (a.levels 1) where
  basis := a.basis
  levels := a.levels
  positive := a.positive
  order _ hi := a.ordered (Nat.one_le_iff_ne_zero.mpr hi)
  rep := a.rep
  reads := a.reads
  smooth := a.regular
  member _ hf := member s hm sm hw hf
  weak := a.weak

include hm sm hw in
theorem value : eigen s m w = a.levels 1 :=
  (a.basisData hm sm hw).value smooth_one (grad_one s m w) rfl

#print axioms value
end Modes
end Changed
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
