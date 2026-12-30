import MSky

/-! # The deck homomorphism of an unbased continuous map
Any two lifts of a connected source that agree at one point agree
everywhere. Apply this twice, first to a translate and then to a product. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint

abbrev SurfaceMap (a : Anchored D) :=
  letI := quotient a
  C(C.Point,C.Point)

structure Realizes (J : Frames a) (R : SurfaceMap a) where
  F : C(Sky,Sky)
  over : ∀ x, down a (F x) = R (down a x)
  ρ : D.Γ →* D.Γ
  lift : ∀ g x, F (move J g x) = move J (ρ g) (F x)

theorem realize
    (J : Frames a) (R : SurfaceMap a) : Nonempty (Realizes J R) := by
  letI := quotient a
  letI := sky_simple
  letI := sky_local
  have cov := deck_cover J
  let o : Sky := ⟨Lifted.base,baseOk⟩
  let f : C(Sky,C.Point) := R.comp ⟨down a,cov.continuous⟩
  let y : Sky := ⟨a.coding.sectionPt (f o),a.coding.normalized _⟩
  obtain ⟨F,⟨_,hF⟩,_⟩ := cov.existsUnique_continuousMap_lifts f o y (a.coding.sectionProj _)
  have over (x : Sky) : down a (F x) = R (down a x) := congrFun hF x
  have single (g : D.Γ) : ∃ w : D.Γ, ∀ x, F (move J g x) = move J w (F x) := by
    obtain ⟨w,hw⟩ := orbit J (u := F o) (v := F (move J g o))
      (by rw [over,over,down_move])
    refine ⟨w,?_⟩
    have h : F ∘ move J g = move J w ∘ F := by
      apply cov.eq_of_comp_eq (F.continuous.comp (move_cont J g))
        ((move_cont J w).comp F.continuous) _ o hw.symm
      funext x
      simp only [Function.comp_apply,over,down_move]
    exact congrFun h
  choose ρ h using single
  have one (x : Sky) : move J 1 x = x := Subtype.ext (J.one _)
  refine ⟨F,over,⟨⟨ρ,?_⟩,?_⟩,h⟩
  · apply deck_free J (F o)
    change move J (ρ 1) (F o) = move J 1 (F o)
    rw [←h,one,one]
  · intro g k
    apply deck_free J (F o)
    change move J (ρ (g*k)) (F o) = move J (ρ g * ρ k) (F o)
    rw [←h,move_mul,move_mul,h,h]

#print axioms realize
end Joint
end
end Klein.Pants.Weave.Paving
