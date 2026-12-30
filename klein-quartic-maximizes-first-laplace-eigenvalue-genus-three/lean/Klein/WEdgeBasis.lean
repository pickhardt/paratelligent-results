import WStrips
import WCodes
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # A countable Hilbert basis for the edge space

In a separable Hilbert space every orthonormal set is countable:
its distinct points are at distance √2. The disjoint subarcs rule
out a finite Hilbert basis for the side measure. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 31000

theorem edge_second_countable : SecondCountableTopology EdgeL := by
  letI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

private theorem basis_countable {w : Set EdgeL} (b : HilbertBasis w ℝ EdgeL)
    (e : ⇑b = ((↑) : w → EdgeL)) : Countable w := by
  letI := edge_second_countable
  haveI : DiscreteTopology w := by
    apply DiscreteTopology.of_forall_le_dist (r:=1) zero_lt_one
    intro i j h
    change 1 ≤ dist (i.val) (j.val)
    rw [← congrFun e i,← congrFun e j,dist_eq_norm]
    have eq := norm_sub_sq_real (b i) (b j)
    rw [b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,b.orthonormal.inner_eq_zero h] at eq
    nlinarith only [eq,norm_nonneg (b i - b j)]
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private theorem basis_infinite {w : Set EdgeL} (b : HilbertBasis w ℝ EdgeL) : Infinite w := by
  constructor
  intro h
  letI := Fintype.ofFinite w
  exact Strips.infinite_dim (FiniteDimensional.of_fintype_basis b.toOrthonormalBasis.toBasis)

def edgeBasis : HilbertBasis ℕ ℝ EdgeL := by
  classical
  let w := (exists_hilbertBasis ℝ EdgeL).choose
  let b := (exists_hilbertBasis ℝ EdgeL).choose_spec.choose
  letI : Countable w := basis_countable b (exists_hilbertBasis ℝ EdgeL).choose_spec.choose_spec
  letI : Infinite w := basis_infinite b
  let e : ℕ ≃ w := Classical.choice nonempty_equiv_of_countable
  refine HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_
  rw [e.surjective.range_comp,b.dense_span]

#print axioms edgeBasis
end
end Klein.Stability.Tiles.Triangulation.Standard
