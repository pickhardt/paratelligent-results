import AMarkNielsen

/-! # Equal primitive homology classes are conjugate

The change between the adjusted bases acts trivially on homology by
induction on group words. Nielsen's kernel property therefore provides a
single conjugator. -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

namespace Handle.Homology
variable {H : Type} [Group H] {x y u v : H} (D : Handle.Homology H)

include D in
theorem transition (h : generate x u) (k : generate y v) :
    ∃ f : H ≃* H, f x = y ∧ f u = v := by
  obtain ⟨a,ha,ka⟩ := D.change _ _ h
  obtain ⟨b,hb,kb⟩ := D.change _ _ k
  exact ⟨a.symm.trans b,
    by rw [← ha,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,hb],
    by rw [← ka,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,kb]⟩

theorem nielsen (x y : H) (a : primary x) (b : primary y) (e : D.ab x = D.ab y) :
    ∃ z, z*x = y*z := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,k⟩ := b
  obtain ⟨w,j,eq⟩ := D.adjust h k e
  obtain ⟨f,hf,kf⟩ := D.transition h j
  have t : ∀ g, D.ab (f g) = D.ab g := by
    apply h (fun g => D.ab (f g) = D.ab g)
    · rw [map_one]
    · intro p q hp hq
      rw [map_mul,D.add,D.add,hp,hq]
    · intro p hp
      rw [map_inv,D.reverse,D.reverse,hp]
    · rw [hf,e]
    · rw [kf,eq]
  obtain ⟨g,hg⟩ := D.kernel f t
  exact ⟨g,by rw [hg x,hf]⟩

#print axioms nielsen
end Handle.Homology
end
end Klein.Spline.Deck.Patches.Window

