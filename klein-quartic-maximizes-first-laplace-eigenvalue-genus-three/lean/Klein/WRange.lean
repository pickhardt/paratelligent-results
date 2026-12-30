import WStore

/-! # Solving the shifted equation by closed range

The matching conditions cut out a closed linear subspace of the
completed jets. Coercivity makes the range of the shifted Laplacian
closed. Each scalar eigenfunction lies in this range since one plus
its eigenvalue is positive, so density gives surjectivity. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 36000

private def matching : Submodule ℝ Raw where
  carrier := {w | w ∈ D ∧ Matches w}
  zero_mem' := ⟨D.zero_mem,fun i => by rw [map_zero,map_zero]⟩
  add_mem' := by
    intro w v hw hv
    refine ⟨D.add_mem hw.1 hv.1,fun i => ?_⟩
    rw [map_add,map_add,hw.2 i,hv.2 i]
  smul_mem' := by
    intro c w hw
    refine ⟨D.smul_mem c hw.1,fun i => ?_⟩
    rw [map_smul,map_smul,hw.2 i]

private theorem matching_closed : IsClosed (matching : Set Raw) := by
  have d : IsClosed (D : Set Raw) := Submodule.isClosed_topologicalClosure _
  change IsClosed ((D : Set Raw) ∩ {w : Raw | ∀ i, bank false i w = bank true i w})
  rw [Set.setOf_forall]
  exact d.inter (isClosed_iInter fun i => isClosed_eq (bank false i).continuous (bank true i).continuous)

private def shift : matching →L[ℝ] Bulk :=
  (valL + delta).comp matching.subtypeL

private theorem shift_closed (h : ∃ C : ℝ, ∀ z : D, Matches z.val → ‖z.val‖ ≤ C * ‖shiftedL z‖) :
    IsClosed (LinearMap.range shift : Set Bulk) := by
  letI : CompleteSpace matching := matching_closed.completeSpace_coe
  obtain ⟨C,q⟩ := h
  have m : AntilipschitzWith C.toNNReal shift := by
    apply shift.antilipschitz_of_bound
    intro w
    exact (q ⟨w.val,w.property.1⟩ w.property.2).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  exact m.isClosed_range shift.uniformContinuous

variable {g : ℝ}

private theorem modes_in_range (b : Eigenbasis g) :
    Submodule.span ℝ (Set.range (includeL ∘ b.mode)) ≤ LinearMap.range shift := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have p : 0 ≤ b.scalar.eigen i := b.scalar.zero ▸ b.scalar.monotone (Nat.zero_le i)
  have u : 1 + b.scalar.eigen i ≠ 0 := by positivity
  have m : (1+b.scalar.eigen i) • includeL (b.mode i) ∈ LinearMap.range shift := by
    refine ⟨⟨(b.mode i).val,(b.mode i).property,b.global i⟩,?_⟩
    change includeL (b.mode i) + delta (b.mode i).val = _
    rw [b.eigen,add_smul,one_smul]
  have k := (LinearMap.range shift).smul_mem (1 + b.scalar.eigen i)⁻¹ m
  rw [inv_smul_smul₀ u] at k
  exact k

theorem Eigenbasis.solve (b : Eigenbasis g)
    (h : ∃ C : ℝ, ∀ z : D, Matches z.val → ‖z.val‖ ≤ C * ‖shiftedL z‖) :
    ∀ f : Bulk, ∃ w : D, Matches w.val ∧ shiftedL w = f := by
  have onto : ⊤ ≤ LinearMap.range shift :=
    b.dense.trans (Submodule.topologicalClosure_minimal _ (modes_in_range b) (shift_closed h))
  intro f
  obtain ⟨w,e⟩ := onto (show f ∈ (⊤ : Submodule ℝ Bulk) from Submodule.mem_top)
  exact ⟨⟨w.val,w.property.1⟩,w.property.2,e⟩

#print axioms Eigenbasis.solve
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
