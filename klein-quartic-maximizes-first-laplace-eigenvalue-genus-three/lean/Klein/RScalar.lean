import WRealized

/-! # The reference eigenvalue from the scalar quartic

Taking the scalar spectral projection before any perturbation gives the
tight enclosure without constructing stress fields or deformation data.
-/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 37000

variable {u : UpperUniformization} {g : ℝ}

/-- A normalization independent of the choice of any extremizing surface. -/
theorem ScalarInputs.tight (s : ScalarInputs u g) :
    2.67793290664785 < g ∧ g < 2.67793290664788 := by
  let p := s.analysis.tiling.sectionData.data.model.col.column.localColumn.projection
  have h : 0 < p.normY := by linarith [p.size]
  have e : |g-p.l| *p.normY ≤ 1/10^39 + 6/10^26 := by
    apply le_of_mul_le_mul_right _ h
    simpa only [pow_two, mul_assoc] using p.residual
  have r := mul_le_mul_of_nonneg_left p.size (abs_nonneg (g-p.l))
  constructor <;> linarith only [p.decimal.1,p.decimal.2,e,r,le_abs_self (g-p.l),
    neg_le_abs (g-p.l)]

#print axioms ScalarInputs.tight
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
