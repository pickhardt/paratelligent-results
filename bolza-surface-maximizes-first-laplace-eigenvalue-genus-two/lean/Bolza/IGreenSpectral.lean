import IGreenCalculus
import IGreenStokes
import NineteenSurface

/-! # From a spectral basis to a resolution

The disk area and coordinate laws give the calculus on probability
area and every finite rescaling. The spectral data contain only the
orthonormal basis, ordered eigenvalues and classical representatives.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

structure SpectralData (μ : Measure X) (p : X → ℂ → X) where
  b : Spectrum (Lp ℝ 2 μ)
  constant : (b.fn 0 : X → ℝ) =ᵐ[μ] fun _ => (Real.sqrt (4*Real.pi))⁻¹
  lam : ℕ → ℝ
  ordered : Monotone lam
  φ : ℕ → X → ℝ
  version : ∀ i, (b.fn (i+1) : X → ℝ) =ᵐ[μ] φ i
  smooth : ∀ i, C2 p (φ i)
  eigen : ∀ i x, lap p (φ i) x = lam i * φ i x

variable {μ ν : Measure X} {p : X → ℂ → X}

def SpectralData.resolution [IsFiniteMeasure μ] (s : SpectralData μ p)
    (c : Tube.Centered p) (h : Stokes c μ) : Resolution μ p where
  calculus := calculus_of_stokes c h
  b := s.b
  constant := s.constant
  lam := s.lam
  ordered := s.ordered
  φ := s.φ
  version := s.version
  smooth := s.smooth
  eigen := s.eigen

theorem calculus_of_charts [T2Space X] [IsFiniteMeasure ν]
    (c : Tube.Centered p) (chart : ∀ x, Disk.Chart ν (p x)) : Calculus ν p :=
  calculus_of_stokes c (stokes_of_charts c chart)

#print axioms SpectralData.resolution
#print axioms calculus_of_charts
end
end Bolza.Quasi.Surface
