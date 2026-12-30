import TwentyLiftDeck

/-! # Descent of the three disk symmetries

A section of the disk covering suffices to construct the point maps.
Fiber preservation removes the dependence on the chosen lifts.
An alternative input describes the fibers by the normal closure of the
real-axis period in the disk triangle group.
-/
namespace Bolza.Quasi.Mirrors
variable {X : Type} {f : ℂ → X}

structure Descent (f : ℂ → X) : Prop where
  flip : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → f z = f w → f (star z) = f (star w)
  rot : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → f z = f w → f (spin z) = f (spin w)
  cross : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → f z = f w → f (circle z) = f (circle w)
  period : ∀ z : ℂ, ‖z‖ < 1 → f (axial z) = f z

theorem Descent.lifts (a : Descent f) (onto : ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x) :
    ∃ F R C, Lifts f F R C := by
  choose p hp e using onto
  refine ⟨f ∘ star ∘ p, f ∘ spin ∘ p, f ∘ circle ∘ p,
    Lifts.of_period (fun x => ⟨p x,hp x,e x⟩) ?_ ?_ ?_ a.period⟩
  · exact fun z hz => a.flip _ _ (hp _) hz (e _)
  · exact fun z hz => a.rot _ _ (hp _) hz (e _)
  · exact fun z hz => a.cross _ _ (hp _) hz (e _)

/-- Disk isometries only occur as simultaneous transforms of two ends
of a side pairing. A mirror by itself is never a fiber identification. -/
inductive AxialStep : ℂ → ℂ → Prop
  | axialPair {z : ℂ} : ‖z‖ < 1 → AxialStep (axial z) z
  | conjugate {z w : ℂ} : AxialStep z w → AxialStep (star z) (star w)
  | rotate {z w : ℂ} : AxialStep z w → AxialStep (spin z) (spin w)
  | reflect {z w : ℂ} : AxialStep z w → AxialStep (circle z) (circle w)

abbrev AxialChain := Relation.EqvGen AxialStep

private theorem paired {z w : ℂ} (a : AxialChain z w) (g : ℂ → ℂ)
    (act : ∀ {u v}, AxialStep u v → AxialStep (g u) (g v)) :
    AxialChain (g z) (g w) := by
  induction a with
  | rel _ _ t => exact .rel _ _ (act t)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

def AxialQuotient (f : ℂ → X) : Prop :=
  ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → (f z = f w ↔ AxialChain z w)

theorem AxialQuotient.descent (a : AxialQuotient f) : Descent f where
  flip _ _ hz hw e := (a _ _ (star_inside hz) (star_inside hw)).mpr
    (paired ((a _ _ hz hw).mp e) star AxialStep.conjugate)
  rot _ _ hz hw e := (a _ _ (spin_inside hz) (spin_inside hw)).mpr
    (paired ((a _ _ hz hw).mp e) spin AxialStep.rotate)
  cross _ _ hz hw e := (a _ _ (circle_inside hz) (circle_inside hw)).mpr
    (paired ((a _ _ hz hw).mp e) circle AxialStep.reflect)
  period _ hz := (a _ _ (axial_inside hz) hz).mpr (.rel _ _ (.axialPair hz))

#print axioms Descent.lifts
#print axioms AxialQuotient.descent
end Bolza.Quasi.Mirrors
