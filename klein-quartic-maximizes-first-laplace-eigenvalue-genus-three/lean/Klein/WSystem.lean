import WPack
import WSpectral

/-! Derivation of the scalar spectral data on the closed graph.
L² coefficients refer to the values of the eigenfunctions, whereas
the encoded domain vectors retain all derivatives and traces. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

namespace Coding
variable (c : Coding) (a : Laws) {g : ℝ}

def modes (b : Eigenbasis g) (i : ℕ) := c.graph.index.symm (b.mode i)

theorem mode_eq (b : Eigenbasis g) (i : ℕ) :
    c.graph.jet (c.modes b i) = (b.mode i).val := c.graph.index_eq _

theorem modes_val (b : Eigenbasis g) :
    (c.domain a).u ∘ c.modes b = includeL ∘ b.mode := by
  funext i
  exact congrArg valL (c.mode_eq b i)

def system (b : Eigenbasis g) : ScalarBasis (c.domain a) g where
  scalar := b.scalar
  mode := c.modes b
  global i := by
    rw [global_iff_matches,mode_eq]
    exact b.global i
  eigen i := by
    change delta (c.graph.jet (c.modes b i)) =
      b.scalar.eigen i • valL (c.graph.jet (c.modes b i))
    rw [mode_eq]
    exact b.eigen i
  orthonormal := by rw [modes_val]; exact b.orthonormal
  dense := by rw [modes_val]; exact b.dense
  shifted := c.shifted a
  faithful := c.faithful a

#print axioms system
end Coding
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
