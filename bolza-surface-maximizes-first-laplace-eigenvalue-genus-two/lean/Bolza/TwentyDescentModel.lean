import TwentyDescent

/-! # The explicit quotient by the axial side pairing and its conjugates

The quotient below carries the three maps without further assumptions.
A marked equivalence from it transports the construction to another
presentation of the surface. This file concerns the set quotient only.
-/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 1900000
abbrev OpenDisk := {z : ℂ // ‖z‖ < 1}

def axialSetoid : Setoid OpenDisk where
  r z w := AxialChain z.val w.val
  iseqv := ⟨fun _ => .refl _,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

def AxialSurface := Quotient axialSetoid

namespace AxialSurface
def mk (z : OpenDisk) : AxialSurface := Quotient.mk axialSetoid z

def projection (z : ℂ) : AxialSurface :=
  if h : ‖z‖ < 1 then mk ⟨z,h⟩ else mk ⟨0,by simp⟩

theorem eq_mk {z : ℂ} (h : ‖z‖ < 1) : projection z = mk ⟨z,h⟩ :=
  dif_pos h

theorem model : AxialQuotient projection := by
  intro z w hz hw
  rw [eq_mk hz,eq_mk hw]
  exact ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

theorem onto (x : AxialSurface) : ∃ z : ℂ, ‖z‖ < 1 ∧ projection z = x := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep (s:=axialSetoid) x
  exact ⟨z,z.property,eq_mk z.property⟩

theorem action : ∃ F R C, Lifts projection F R C :=
  model.descent.lifts onto

variable {X : Type} {f : ℂ → X}

theorem marked (e : AxialSurface ≃ X)
    (h : ∀ z : OpenDisk, e (mk z) = f z.val) : AxialQuotient f := by
  intro z w hz hw
  have k := model z w hz hw
  rw [eq_mk hz,eq_mk hw] at k
  rw [← h ⟨z,hz⟩,← h ⟨w,hw⟩,e.injective.eq_iff]
  exact k

def identify (a : AxialQuotient f) (surj : ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x) :
    AxialSurface ≃ X := by
  let g : AxialSurface → X := Quotient.lift (s:=axialSetoid) (fun z => f z.val)
    (fun z w e => (a _ _ z.property w.property).mpr e)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y
    obtain ⟨z,rfl⟩ := Quotient.exists_rep (s:=axialSetoid) x
    obtain ⟨w,rfl⟩ := Quotient.exists_rep (s:=axialSetoid) y
    exact fun e => Quotient.sound ((a _ _ z.property w.property).mp e)
  · intro x
    obtain ⟨z,hz,rfl⟩ := surj x
    exact ⟨mk ⟨z,hz⟩,rfl⟩

theorem identify_mk (a : AxialQuotient f) (surj : ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x)
    (z : OpenDisk) : identify a surj (mk z) = f z.val := rfl

theorem identification_iff :
    (AxialQuotient f ∧ ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x) ↔
    ∃ e : AxialSurface ≃ X, ∀ z : OpenDisk, e (mk z) = f z.val := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨identify a h,identify_mk a h⟩
  · rintro ⟨e,h⟩
    refine ⟨marked e h,?_⟩
    intro x
    obtain ⟨z,hz,k⟩ := onto (e.symm x)
    rw [eq_mk hz] at k
    exact ⟨z,hz,(h ⟨z,hz⟩).symm.trans ((congrArg e k).trans (e.apply_symm_apply x))⟩

#print axioms identification_iff
#print axioms action
#print axioms marked
#print axioms identify
end AxialSurface
end
end Bolza.Quasi.Mirrors
