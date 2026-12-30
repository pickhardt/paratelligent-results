import QTransport

/-! Left multiplication by a reflection pairs the two orientation classes.
An extra projective map outside the preserving action would therefore
give 169 distinct projective automorphisms of the quartic. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical ComplexColumn
open Symmetry.Projective (relative times_relative)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 28000

abbrev PositiveLabel := {k : Symmetry.G // (item k).sign = true}

theorem positive_count : Fintype.card PositiveLabel = 168 := by
  obtain ⟨k,hk⟩ := labelled_element (Atlas.wall 0)
  have e : (item k).sign = false := by rw [hk]; decide
  let flip : PositiveLabel ≃ {l : Symmetry.G // ¬ (item l).sign = true} :=
    (relative k).symm.subtypeEquiv (by
      intro l
      have h := times_relative k ((relative k).symm l)
      rw [Equiv.apply_symm_apply] at h
      rw [← h,times_sign,e]
      simp)
  have t := Fintype.card_congr flip
  rw [Fintype.card_subtype_compl,show Fintype.card Symmetry.G = 336 from Fintype.card_fin _] at t
  change Fintype.card PositiveLabel = 336 - Fintype.card PositiveLabel at t
  omega

def ProjectiveBound : Prop := ∀ (T : Type) [Fintype T] (f : T → Automorphism),
    (∀ i j, (∀ p : Triple, p ≠ 0 → klein p = 0 →
      SamePoint (paint (f i).A p) (paint (f j).A p)) → i = j) →
    Fintype.card T ≤ 168

theorem ProjectiveBound.full (bound : ProjectiveBound) (f : PositiveLabel → Automorphism)
    (inj : ∀ i j, (∀ p : Triple, p ≠ 0 → klein p = 0 →
      SamePoint (paint (f i).A p) (paint (f j).A p)) → i = j)
    (r : Automorphism) :
    ∃ i, ∀ p : Triple, p ≠ 0 → klein p = 0 → SamePoint (paint (f i).A p) (paint r.A p) := by
  by_contra missing
  let g : Option PositiveLabel → Automorphism
    | none => r
    | some i => f i
  have t : Fintype.card (Option PositiveLabel) ≤ 168 := by
    apply bound _ g
    intro i j e
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        exfalso
        apply missing
        refine ⟨j,fun p hp he => ?_⟩
        obtain ⟨z,hz,eq⟩ := e p hp he
        change paint r.A p = z • paint (f j).A p at eq
        exact ⟨z⁻¹,inv_ne_zero hz,by rw [eq,inv_smul_smul₀ hz]⟩
    | some i =>
      cases j with
      | none => exact (missing ⟨i,e⟩).elim
      | some j => exact congrArg some (inj i j e)
  rw [Fintype.card_option,positive_count] at t
  omega

#print axioms positive_count
#print axioms ProjectiveBound.full
end
end Klein.Stability.Tiles.Triangulation
