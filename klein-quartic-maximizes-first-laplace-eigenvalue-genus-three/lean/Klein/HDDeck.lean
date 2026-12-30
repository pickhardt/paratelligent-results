import HDShift
import FourteenDegreeCoordinates

/-! # A simultaneous lift from the one-cuff twist law

The surface is unchanged by adding one circumference at one
Fenchel–Nielsen coordinate. Iterating inside the positive cuff
domain produces every integral multitwist. -/
namespace Klein.Pants
open Box Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

def unitTurn (x : Point) (i : ℕ) : Point := fun k =>
  if k = twist i then x k + 2*x (cuff i) else x k

def TwistLaw {X M : Type} (C : FenchelNielsen M) (f : M → X) : Prop :=
  ∀ p q i, i < 6 → C.coord q = unitTurn (C.coord p) i → f q = f p

def prefixTurns (m : ℕ → ℤ) (i : ℕ) (v : ℤ) (j : ℕ) :=
  if j < i then m j else if j = i then v else 0

private theorem push (x : Point) (m : ℕ → ℤ) {i : ℕ} (hi : i < 6) (v : ℤ) :
    adjust x (prefixTurns m i (v+1)) =
      unitTurn (adjust x (prefixTurns m i v)) i := by
  funext k
  rw [unitTurn,adjust_cuff]
  split
  next e =>
    subst k
    simp [adjust,twist,prefixTurns,Nat.mod_eq_of_lt hi]
    ring
  next e =>
    unfold adjust
    split
    · rfl
    next h =>
      have j : k.val-6 ≠ i := by
        intro z
        apply e
        apply Fin.ext
        simp only [twist,Nat.mod_eq_of_lt hi]
        omega
      simp only [prefixTurns,if_neg j]

namespace TwistLaw
variable {X M : Type} {C : FenchelNielsen M} {f : M → X} (a : TwistLaw C f)
include a

theorem lift (p : M) (m : ℕ → ℤ) :
    ∃ q, C.coord q = adjust (C.coord p) m ∧ f q = f p := by
  let x := C.coord p
  have existsAt (v : ℕ → ℤ) : ∃ q, C.coord q = adjust x v := by
    change adjust x v ∈ Set.range C.coord
    rw [C.range]
    exact positive (C.valid p)
  choose F hf using existsAt
  have shift (i : ℕ) (hi : i < 6) (v : ℤ) :
      f (F (prefixTurns m i (v+1))) = f (F (prefixTurns m i v)) := by
    apply a _ _ i hi
    rw [hf,hf,push x m hi]
  have over (i : ℕ) (hi : i < 6) (v : ℤ) :
      f (F (prefixTurns m i v)) = f (F (prefixTurns m i 0)) := by
    induction v using Int.induction_on with
    | hz => rfl
    | hp n ih => exact (shift i hi _).trans ih
    | hn n ih =>
      have h := shift i hi (-(n:ℤ)-1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have pref (i : ℕ) (hi : i ≤ 6) : f (F (prefixTurns m i 0)) = f p := by
    induction i with
    | zero =>
      apply congrArg f
      apply C.marked
      rw [hf]
      funext k
      simp [adjust,prefixTurns,x]
    | succ i ih =>
      have e : prefixTurns m (i+1) 0 = prefixTurns m i (m i) := by
        funext j
        unfold prefixTurns
        split_ifs <;> first | rfl | omega | congr 1
      rw [e, over i (by omega)]
      exact ih (by omega)
  refine ⟨F (prefixTurns m 6 0),?_,pref 6 le_rfl⟩
  rw [hf]
  funext k
  have h : k.val - 6 < 6 := by omega
  simp [adjust,prefixTurns,h,x]

#print axioms lift
end TwistLaw
end
end Klein.Pants
