import WControl

/-! # From smooth spectral sums to the matched domain

Only finite sums of scalar eigenfunctions need the integrated Bochner
identity. On their closure it follows by continuity and makes the
shifted map bounded below. Its range is then closed and contains every
eigenfunction. Uniqueness identifies this closure with the entire
matched domain. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

set_option synthInstance.maxHeartbeats 180000
local instance dNorm : NormedSpace ℝ D where
  norm_smul_le c x := norm_smul_le c x.val

variable {g : ℝ}

def smoothSpan (b : Eigenbasis g) : Submodule ℝ D := Submodule.span ℝ (Set.range b.mode)

theorem smoothSpan_matches (b : Eigenbasis g) (w : D) (hw : w ∈ smoothSpan b) :
    Matches w.val := by
  unfold smoothSpan at hw
  induction hw using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,rfl⟩ := h
    exact b.global i
  | zero =>
    intro i
    change bank false i 0 = bank true i 0
    rw [map_zero,map_zero]
  | add x y _ _ hx hy =>
    intro i
    change bank false i (x.val+y.val) = bank true i (x.val+y.val)
    rw [map_add,map_add,hx i,hy i]
  | smul c x _ hx =>
    intro i
    change bank false i (c • x.val) = bank true i (c • x.val)
    rw [map_smul,map_smul,hx i]

private theorem matching_limit (b : Eigenbasis g) (w : D)
    (hw : w ∈ (smoothSpan b).topologicalClosure) : Matches w.val := by
  intro i
  have d : IsClosed {z : D | bank false i z.val = bank true i z.val} :=
    isClosed_eq ((bank false i).continuous.comp continuous_subtype_val)
      ((bank true i).continuous.comp continuous_subtype_val)
  exact closure_minimal (s := (smoothSpan b : Set D)) (fun z hz => smoothSpan_matches b z hz i) d hw

private theorem bochner_limit (b : Eigenbasis g)
    (h : ∀ w ∈ smoothSpan b, H2 w.val = ‖delta w.val‖^2 + G2 w.val)
    (w : D) (hw : w ∈ (smoothSpan b).topologicalClosure) :
    H2 w.val = ‖delta w.val‖^2 + G2 w.val := by
  have d : IsClosed {z : D | H2 z.val = ‖delta z.val‖^2 + G2 z.val} := by
    unfold H2 G2
    exact isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (s := (smoothSpan b : Set D)) (fun z hz => h z hz) d hw

private theorem map_closed {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Submodule ℝ X) (u : X →L[ℝ] Y) (d : IsClosed (s : Set X))
    (h : ∀ x ∈ s, ‖x‖ ≤ 25 * ‖u x‖) : IsClosed (s.map u.toLinearMap : Set Y) := by
  letI : CompleteSpace s := d.completeSpace_coe
  have l : AntilipschitzWith 25 (u.comp s.subtypeL) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    rw [NNReal.coe_ofNat]
    exact h _ x.property
  rw [Submodule.map_coe,Set.image_eq_range]
  exact l.isClosed_range (u.comp s.subtypeL).uniformContinuous

private theorem modes_in_image (b : Eigenbasis g) :
    Submodule.span ℝ (Set.range (includeL ∘ b.mode)) ≤
      (smoothSpan b).topologicalClosure.map shiftedL := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have p : 0 ≤ b.scalar.eigen i := b.scalar.zero ▸ b.scalar.monotone (Nat.zero_le i)
  have u : 1 + b.scalar.eigen i ≠ 0 := by positivity
  have m : (1+b.scalar.eigen i) • includeL (b.mode i) ∈
      (smoothSpan b).topologicalClosure.map shiftedL := by
    refine ⟨b.mode i,(smoothSpan b).le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩),?_⟩
    change includeL (b.mode i) + delta (b.mode i).val = _
    rw [b.eigen,add_smul,one_smul]
  have k := ((smoothSpan b).topologicalClosure.map shiftedL).smul_mem (1+b.scalar.eigen i)⁻¹ m
  rw [inv_smul_smul₀ u] at k
  exact k

private theorem onto_limit (b : Eigenbasis g) (a : Laws)
    (h : ∀ w ∈ smoothSpan b, H2 w.val = ‖delta w.val‖^2 + G2 w.val) :
    ⊤ ≤ (smoothSpan b).topologicalClosure.map shiftedL := by
  have c : IsClosed (D : Set Raw) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace D := c.completeSpace_coe
  refine b.dense.trans (Submodule.topologicalClosure_minimal _ (modes_in_image b) ?_)
  refine map_closed _ ((valL+delta).comp D.subtypeL)
    (smoothSpan b).isClosed_topologicalClosure ?_
  intro w hw
  change ‖w.val‖ ≤ 25 * ‖shiftedL w‖
  have f := field_bound b.basis a w
  have d := gradient_bound b.basis a w
  have p : 0 ≤ G2 w.val := by unfold G2; positivity
  have k := energy a w (matching_limit b w hw)
  have j := bochner_limit b h w hw
  apply raw_le _ _ (by positivity) <;> rw [mul_pow,k] <;>
    linarith only [p,j,f,d,sq_nonneg ‖valL w.val‖,sq_nonneg ‖delta w.val‖]

private theorem uniqueness (a : Laws) (faith : Function.Injective includeL)
    (w z : D) (hw : Matches w.val) (hz : Matches z.val) (e : shiftedL w = shiftedL z) :
    w = z := by
  have m : Matches (w-z).val := by
    intro i
    change bank false i (w.val-z.val) = bank true i (w.val-z.val)
    rw [map_sub,map_sub,hw i,hz i]
  have k := energy a (w-z) m
  rw [map_sub,e,sub_self,norm_zero] at k
  have p : 0 ≤ G2 (w-z).val := by unfold G2; positivity
  apply sub_eq_zero.mp
  apply faith
  rw [map_zero]
  change valL (w-z).val = 0
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith only [k,p,sq_nonneg ‖valL (w-z).val‖,sq_nonneg ‖delta (w-z).val‖]

theorem Eigenbasis.bochner (b : Eigenbasis g) (a : Laws) (faith : Function.Injective includeL)
    (h : ∀ w ∈ smoothSpan b, H2 w.val = ‖delta w.val‖^2 + G2 w.val) : Bochner := by
  intro z hz
  obtain ⟨w,hw,e⟩ := onto_limit b a h (show shiftedL z ∈ (⊤ : Submodule ℝ Bulk) from
    Submodule.mem_top)
  rw [← uniqueness a faith w z (matching_limit b w hw) hz e]
  exact bochner_limit b h w hw

#print axioms smoothSpan_matches
#print axioms Eigenbasis.bochner
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
