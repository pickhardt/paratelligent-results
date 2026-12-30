import JEuclidean
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The ordinary real Hilbert basis in unscaled disk coordinates

The first basis vector is the normalized constant. We index the remaining
modes starting at zero. Only the Euclidean equation at the disk centers
is required. The Fourier expansion is a consequence of the Hilbert basis.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}

structure DiskBasis (μ : Measure X) (p : X → ℂ → X) where
  basis : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)
  constant : (basis 0 : X → ℝ) =ᵐ[μ] fun _ => (Real.sqrt (4*Real.pi))⁻¹
  lam : ℕ → ℝ
  ordered : Monotone lam
  φ : ℕ → X → ℝ
  version : ∀ i, (basis (i+1) : X → ℝ) =ᵐ[μ] φ i
  smooth : ∀ i x, ContDiffAt ℝ 2 (φ i ∘ p x) 0
  equation : ∀ i x, GreenDisk.trace (φ i ∘ p x) = -4 * lam i * φ i x

def DiskBasis.spectralData (d : DiskBasis μ p) : SpectralData μ p where
  b := {
    fn := d.basis
    orthogonal := d.basis.orthonormal
    complete := fun v => by
      simpa only [HilbertBasis.repr_apply_apply] using d.basis.hasSum_repr v
  }
  constant := d.constant
  lam := d.lam
  ordered := d.ordered
  φ := d.φ
  version := d.version
  smooth i := of_disk_C2 (d.smooth i)
  eigen i x := by
    rw [lap_disk (d.smooth i),d.equation]
    ring

#print axioms DiskBasis.spectralData
end
end Bolza.Quasi.Surface
