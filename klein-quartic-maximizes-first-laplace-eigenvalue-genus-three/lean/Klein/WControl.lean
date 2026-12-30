import WEstimate

/-! The shifted energy controls every component in the product norm.
No prior inverse for the shifted operator enters this estimate. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

private theorem sq_left {x y m : ℝ} (e : x^2 + y^2 ≤ m^2) (p : 0 ≤ m) :
    x ≤ m ∧ y ≤ m :=
  ⟨le_of_sq_le_sq (by linarith only [e,sq_nonneg y]) p,
   le_of_sq_le_sq (by linarith only [e,sq_nonneg x]) p⟩

theorem raw_le (z : Raw) (m : ℝ) (hm : 0 ≤ m)
    (v : ‖valL z‖^2 ≤ m^2) (r : G2 z ≤ m^2) (s : H2 z ≤ m^2)
    (e : B2 z false ≤ m^2) (d : B2 z true + T2 z ≤ m^2) : ‖z‖ ≤ m := by
  unfold H2 at s
  have A := sq_left r hm
  have B := sq_left (le_trans (le_add_of_nonneg_right (by positivity)) s) hm
  have C := sq_left (le_trans (le_add_of_nonneg_left (by positivity)) s) hm
  have E := sq_left e hm
  have F := sq_left (le_trans (le_add_of_nonneg_right (show 0 ≤ T2 z by unfold T2; positivity)) d) hm
  have I := sq_left (le_trans (le_add_of_nonneg_left (show 0 ≤ B2 z true by unfold B2; positivity)) d) hm
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hm,Bool.forall_bool]
  exact ⟨le_of_sq_le_sq v hm,A,⟨B,C⟩,⟨⟨E.1,F.1⟩,E.2,F.2⟩,I⟩

theorem control (b : HilbertBasis ℕ ℝ Bulk) (a : Laws) (h : Bochner) :
    ∃ C : ℝ, ∀ w : D, Matches w.val → ‖w.val‖ ≤ C * ‖shiftedL w‖ := by
  refine ⟨25,?_⟩
  intro w u
  have f := field_bound b a w
  have d := gradient_bound b a w
  have p : 0 ≤ G2 w.val := by unfold G2; positivity
  have k := energy a w u
  have j := h w u
  apply raw_le _ _ (by positivity) <;> rw [mul_pow,k] <;>
    linarith only [p,j,f,d,sq_nonneg ‖valL w.val‖,sq_nonneg ‖delta w.val‖]

#print axioms control
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
