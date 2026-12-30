import NextDeck
import TwentyMark

/-! # The octagon relation and the axial quotient

The rotations of the real-axis translation give all eight directed
side pairings. Conversely, each of the three mirrors carries a pairing
to a chain of pairings. For the circular mirror this uses the explicit
conjugation words.
-/
namespace Bolza.Quasi.Mirrors.Oct
open Relation
set_option maxHeartbeats 1800000
variable {X : Type} {f : ℂ → X}

def Step (z w : ℂ) : Prop := ∃ j : Fin 8, ‖w‖ < 1 ∧ z = move j w

def Octagon (f : ℂ → X) : Prop :=
  ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → (f z = f w ↔ EqvGen Step z w)

theorem path_chain (l : List (Fin 8)) {z : ℂ} (hz : ‖z‖ < 1) :
    EqvGen Step (path l z) z := by
  induction l with
  | nil => exact .refl _
  | cons j l ih =>
    exact .trans _ _ _ (.rel _ _ ⟨j,path_small l hz,rfl⟩) ih

theorem move_axial (j : Fin 8) {z : ℂ} (hz : ‖z‖ < 1) : AxialStep (move j z) z := by
  have rot (n : ℕ) (w : ℂ) (hw : ‖w‖ < 1) : AxialStep (move n w) w := by
    induction n generalizing w with
    | zero => rw [Nat.cast_zero,move_zero]; exact .axialPair hw
    | succ n ih =>
      have t := (ih _ (star_inside (spin_inside (star_inside hw)))).rotate
      rw [move_spin,spin_star_spin,star_star] at t
      rwa [Nat.cast_succ]
  have e : (↑j.val : Fin 8) = j := by fin_cases j <;> rfl
  simpa only [e] using rot j.val z hz

private theorem lift_chain {r : ℂ → ℂ → Prop} (g : ℂ → ℂ)
    (act : ∀ {u v}, r u v → EqvGen Step (g u) (g v))
    {z w : ℂ} (a : EqvGen r z w) : EqvGen Step (g z) (g w) := by
  induction a with
  | rel _ _ t => exact act t
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

variable (conj : ∀ (j : Fin 8) (z : ℂ), ‖z‖ < 1 →
    circle (move j z) = path (conjugates j) (circle z))
include conj

theorem axial_chain {z w : ℂ} (a : AxialStep z w) : EqvGen Step z w := by
  induction a with
  | axialPair hz => exact .rel _ _ ⟨0,hz,(move_zero _).symm⟩
  | conjugate _ ih =>
    apply lift_chain star _ ih
    rintro _ v ⟨j,hv,rfl⟩
    exact .rel _ _ ⟨-j,star_inside hv,move_star _ _⟩
  | rotate _ ih =>
    apply lift_chain spin _ ih
    rintro _ v ⟨j,hv,rfl⟩
    exact .rel _ _ ⟨j+1,spin_inside hv,move_spin _ _⟩
  | reflect _ ih =>
    apply lift_chain circle _ ih
    rintro _ v ⟨j,hv,rfl⟩
    rw [conj j v hv]
    exact path_chain _ (circle_inside hv)

theorem chain_iff (z w : ℂ) : EqvGen Step z w ↔ AxialChain z w := by
  constructor
  · apply EqvGen.mono
    rintro _ v ⟨j,hv,rfl⟩
    exact move_axial j hv
  · exact lift_chain id (axial_chain conj)

theorem equivalent : Octagon f ↔ AxialQuotient f := by
  unfold Octagon AxialQuotient
  simp only [chain_iff conj]

theorem descent (h : Octagon f) : Descent f :=
  ((equivalent conj).mp h).descent

#print axioms path_chain
#print axioms move_axial
#print axioms axial_chain
#print axioms chain_iff
#print axioms equivalent
#print axioms descent
end Bolza.Quasi.Mirrors.Oct
