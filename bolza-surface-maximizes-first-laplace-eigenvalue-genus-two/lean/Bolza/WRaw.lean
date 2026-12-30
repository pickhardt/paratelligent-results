import ProjAuxGrad
import WBochner
import WCutoff
import WLoss
import WArea

/-! # Project the unglued coefficient

The raw field has simpler symmetry than a smoothed representative.
Only the latter needs a weak lowering derivative. Contractivity moves
the projection back to the raw field inside the existing allowance. -/
namespace Bolza.Quasi.Weight
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

abbrev L (μ : Measure X) := Lp ℂ 2 μ
abbrev Operator (μ : Measure X) := Lowering (L μ) (L μ)

/-- Only the smooth blend occurs in the weak equation. -/
structure Blend (d : Operator μ) (raw : L μ) where
  smooth : L μ
  residual : L μ
  weak : d.Weak smooth residual
  patch : ∀ᵐ x ∂μ, Weight.Patch (raw x) (smooth x) (residual x)

namespace Blend
variable {d : Operator μ} {raw : L μ} (f : Blend d raw)
  (vol : μ.real Set.univ = 4*Real.pi)
theorem contract {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E]
    {d : Lowering E F} (u : E) : ‖d.project u‖ ≤ ‖u‖ := by
  change ‖d.harmonic.orthogonalProjection u‖ ≤ ‖u‖
  exact (d.harmonic.orthogonalProjection.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) d.harmonic.orthogonalProjection_norm_le)

variable [IsFiniteMeasure μ]

include vol in
theorem difference : ‖f.smooth - raw‖ ≤ δ := by
  refine Surface.l2_bound_of_uniform vol _ _ (by norm_num) ?_
  filter_upwards [f.patch,Lp.coeFn_sub f.smooth raw] with x h k
  rw [k,Pi.sub_apply]
  exact h.bounds.1

include vol in
theorem defect : ‖f.residual‖ ≤ 32 * δ := by
  refine (Surface.l2_bound_of_uniform vol _ (32 * 0.00000000001) (by norm_num) ?_).trans ?_
  · filter_upwards [f.patch] with x h
    exact h.sharp
  · unfold δ
    exact (by ring : _ = _).le

include vol in
theorem to_blend : ‖d.project raw - f.smooth‖ ≤ budget := by
  calc
    _ ≤ ‖d.project raw - d.project f.smooth‖ + ‖d.project f.smooth - f.smooth‖ := by
      simpa only [dist_eq_norm] using dist_triangle (d.project raw) (d.project f.smooth) f.smooth
    _ ≤ δ + Real.sqrt 2 * (32 * δ) := by
      rw [← map_sub, norm_sub_rev (d.project f.smooth)]
      refine add_le_add ((contract _).trans ?_) ((d.error _ _ f.weak).trans ?_)
      · rw [norm_sub_rev]
        exact f.difference vol
      · exact mul_le_mul_of_nonneg_left (f.defect vol) (Real.sqrt_nonneg _)
    _ ≤ budget := room

include vol f in
theorem to_raw : ‖d.project raw - raw‖ ≤ budget + δ := by
  have t := dist_triangle (d.project raw) f.smooth raw
  simp only [dist_eq_norm] at t
  exact t.trans (add_le_add (f.to_blend vol) (f.difference vol))

#print axioms defect
#print axioms to_raw
end Blend
end
end Bolza.Quasi.Weight
