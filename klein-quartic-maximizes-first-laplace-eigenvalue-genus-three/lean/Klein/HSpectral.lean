import HSPublished
import HSNeumann

/-! # From normalized triple integrals to the eight-mode bound

`Data` records the one analytic input on each holomorphic orthonormal
basis. It contains no choice of traceless coordinates and no estimates.
The Selberg identity, order and separate tube input enter through
`TestData`. -/
namespace Klein.KMP
open Moments
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

structure Data (lam : ℕ → ℝ) where
  fields : Fields
  nonnegative : ∀ n, 0 ≤ lam n
  groups : Groups
  blocks : ∀ b : Basis3, Published lam fields b groups

/-- Normal convergence is obtained by testing the diagonal index
configurations at 1/4 and −1/2 in the ordinary crossing equation. -/
def Data.kmp {lam : ℕ → ℝ} (a : Data lam) (b : Basis3) :
    MultipleStates lam a.fields b :=
  (a.blocks b).normal a.nonnegative

namespace Equations
variable {lam : ℕ → ℝ} {d : Fields} {b : Basis3} (a : Equations lam d b)

def pairing (i : ℕ) (hi : i < 20) :
    Pairing lam (system.density b d.q d.E 0) (system.density b d.q d.E 1)
      (system.density b d.q d.E 2) i :=
  let p := a.packet i
  ⟨p.size 0 0,p.size 1 1,p.size 2 2,p.size 0 1,p.size 0 2,p.size 1 2,
    fun h => ⟨p.vanishes h 0,p.vanishes h 1,p.vanishes h 2⟩,
    a.joint i hi 0 0,a.joint i hi 1 1,a.joint i hi 2 2,
    a.joint i hi 0 1,a.joint i hi 0 2,a.joint i hi 1 2⟩

def matrix : MatrixCrossing lam d.q d.E system b :=
  ⟨a.pairing,fun i hi => ⟨a.off i hi 0 1 (by decide),a.off i hi 0 2 (by decide),
    a.off i hi 1 2 (by decide)⟩⟩
end Equations

namespace Data
variable {lam l : ℕ → ℝ}
def crossing (a : Data lam) : HermitianCrossing lam :=
  ⟨a.fields.q,a.fields.E,system,fun b => (a.kmp b).equations.matrix⟩

def frame (a : Data lam) (b : TestData lam l) (gap : G ≤ lam 0) : SpectralFrame lam :=
  a.crossing.frame b gap

theorem cluster (a : Data lam) (b : TestData lam l) (gap : G ≤ lam 0) :
    excess lam < 0.0142 := a.crossing.cluster b gap

#print axioms crossing
#print axioms frame
#print axioms cluster
end Data
end
end Klein.KMP

namespace Klein
noncomputable section

/-- A common entry point for the spectral and trace tests. `normal`
concerns general clamped functions on a normal cylinder. In particular
it is independent of the Neumann eigenfunction used in the proof. -/
def TestData.ofCylinder {lam l : ℕ → ℝ} {X : Type} [MeasurableSpace X]
    (normal : Sys.Cylinder X (lam 0) (l 0)) (mode : Sys.FirstMode)
    (ordered : Monotone lam) (sorted : Monotone l)
    (selberg : StandardTrace lam l) : TestData lam l :=
  ⟨sorted,ordered,normal.tube mode,selberg⟩

#print axioms TestData.ofCylinder
end
end Klein
