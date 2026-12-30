import PContour

/-! # The holomorphic period plane and its complex conjugate

A vector in their intersection would pair trivially with its conjugate,
by isotropy. Strict positivity then makes the intersection zero. The
dimension count supplies the full space of periods. -/
namespace Bolza.Geo.Paths
open PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
variable {q : Quintic} {b : Paths q}

private def reflectWeights (y : Weights) : Weights := fun i => conj (y i)

private def doubled (b : Paths q) : (Weights × Weights) →ₗ[ℂ] Ambient where
  toFun t := b.columns t.1 + bar (b.columns (reflectWeights t.2))
  map_add' u v := by
    have e : reflectWeights (u.2 + v.2) = reflectWeights u.2 + reflectWeights v.2 := by
      funext i
      simp [reflectWeights]
    funext i
    simp only [Prod.fst_add, Prod.snd_add, e, map_add, Pi.add_apply, bar]
    ring
  map_smul' r u := by
    have e : reflectWeights (r • u.2) = conj r • reflectWeights u.2 := by
      funext i
      simp [reflectWeights]
    funext i
    simp [e,bar,mul_add]

private theorem Pairing.doubled_injective (h : b.Pairing) :
    Function.Injective (doubled b) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ he
  let z := b.columns x
  let w := b.columns (reflectWeights y)
  change z + bar w = 0 at he
  have e : bar z = -w := by
    rw [eq_neg_of_add_eq_zero_left he]
    funext j
    simp [bar]
  have hx : z ∈ b.plane := h.columns_eq ▸ (show z ∈ LinearMap.range b.columns from ⟨x,rfl⟩)
  have hw : w ∈ b.plane := by
    rw [← h.columns_eq]
    exact ⟨_,rfl⟩
  have hz : z = 0 := by
    by_contra n
    have pos := h.strict hx n
    have iso := b.isotropic (fun f g hf hg => (h _ _ hf hg).isotropic) z hx w hw
    rw [e,map_neg,iso] at pos
    simp at pos
  have hw' : w = 0 := by simpa [hz,bar,funext_iff] using e.symm
  have ey := h.injective_columns (hw'.trans (map_zero b.columns).symm)
  refine Prod.ext (h.injective_columns (hz.trans (map_zero b.columns).symm)) ?_
  funext i
  simpa [reflectWeights] using congrArg (fun v : Weights => conj (v i)) ey

theorem Pairing.decompose (h : b.Pairing) (z : Ambient) :
    ∃ x y : Weights, z = b.columns x + bar (b.columns y) := by
  have dim : Module.finrank ℂ (Weights × Weights) = Module.finrank ℂ Ambient := by
    simp [Weights,Ambient,Module.finrank_prod]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    h.doubled_injective
  obtain ⟨⟨x,y⟩,e⟩ := surj z
  exact ⟨x,reflectWeights y,e.symm⟩

#print axioms Pairing.decompose
end
end Bolza.Geo.Paths
