import FourteenDegreeBase

/-! A single regular inverse image with identity derivative contributes
+1. An empty fiber contributes zero. Constancy along a path follows from
connectedness of the interval, even if the path crosses critical values. -/
namespace Klein.BrouwerDegree
open Set Metric
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : BrouwerDegree E) {F : E → E} {U : Set E} {y : E}
    (o : IsOpen U) (k : IsCompact (closure U)) (c : ContinuousOn F (closure U))

include o k c in
theorem unit_index {x : E} (hx : x ∈ U)
    (h : ∀ z ∈ closure U, F z = F x → z = x)
    (d : HasFDerivAt F (ContinuousLinearMap.id ℝ E) x) :
    D.value F U (F x) = 1 := by
  classical
  have b : F x ∉ F '' frontier U := by
    rintro ⟨z,hz,hf⟩
    rw [frontier,o.interior_eq] at hz
    exact hz.2 ((h z hz.1 hf).symm ▸ hx)
  have t : ∀ z, z ∈ ({x} : Finset E) ↔ z ∈ U ∧ F z = F x := by
    intro z
    rw [Finset.mem_singleton]
    exact ⟨fun e => e.symm ▸ ⟨hx,rfl⟩,fun a => h z (subset_closure a.1) a.2⟩
  have r : ∀ z ∈ ({x} : Finset E), ∃ J : E ≃L[ℝ] E, HasFDerivAt F (J : E →L[ℝ] E) z := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,d⟩
  rw [D.count F U o k c (F x) b {x} t r,Finset.sum_singleton,d.fderiv]
  change (if 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) then (1 : ℤ) else -1) = 1
  rw [LinearMap.det_id,if_pos zero_lt_one]

include o k c in
theorem zero_of_missing (h : y ∉ F '' closure U) : D.value F U y = 0 := by
  have b : y ∉ F '' frontier U := fun ⟨z,hz,e⟩ => h ⟨z,hz.1,e⟩
  have t : ∀ z, z ∈ (∅ : Finset E) ↔ z ∈ U ∧ F z = y := by
    intro z
    exact ⟨fun e => (by simp at e),fun a => (h ⟨z,subset_closure a.1,a.2⟩).elim⟩
  rw [D.count F U o k c y b ∅ t (by simp), Finset.sum_empty]

include o k c in
theorem along {γ : ℝ → E} (a : ContinuousOn γ (Icc 0 1))
    (b : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ F '' frontier U) :
    D.value F U (γ 0) = D.value F U (γ 1) := by
  let p : ↥(Icc (0 : ℝ) 1) → ↥((F '' frontier U)ᶜ) :=
    fun t => ⟨γ t.val,b t.val t.property⟩
  have hp : Continuous p :=
    (continuousOn_iff_continuous_restrict.mp a).subtype_mk _
  have hc := (D.constancy F U o k c).comp_continuous hp
  exact hc.apply_eq_of_preconnectedSpace ⟨0,le_rfl,zero_le_one⟩ ⟨1,zero_le_one,le_rfl⟩

#print axioms unit_index
#print axioms zero_of_missing
#print axioms along
end
end Klein.BrouwerDegree
