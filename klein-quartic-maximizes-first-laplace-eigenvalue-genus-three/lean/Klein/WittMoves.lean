import WittBase
namespace Klein.Witt
open Klein.Pf
set_option maxHeartbeats 1200000

theorem crossBits (x y : Nat) :
   cross x y = ((x.testBit 3 && y.testBit 0 ^^ y.testBit 3 && x.testBit 0) ^^
     (x.testBit 4 && y.testBit 1 ^^ y.testBit 4 && x.testBit 1) ^^
     (x.testBit 5 && y.testBit 2 ^^ y.testBit 5 && x.testBit 2)) := by
  have f (z : Nat) : ((z &&& 1) == 1) = z.testBit 0 := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.testBit_zero,Nat.and_one_is_mod]
  simp only [cross,f,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_and]

theorem crossSym (x y : Nat) : cross x y = cross y x := by
  unfold cross
  rw [Nat.xor_comm ((x >>> 3) &&& y)]

theorem crossSelf (x : Nat) : cross x x = false := by
  simp [crossBits]

private theorem rect (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert

theorem crossAdd (x y z : Nat) : cross (x ^^^ y) z = (cross x z ^^ cross y z) := by
  simp only [crossBits,Nat.testBit_xor,Bool.and_xor_distrib_left,Bool.and_xor_distrib_right]
  rw [rect (x.testBit 3 && z.testBit 0),
      rect (x.testBit 4 && z.testBit 1),
      rect (x.testBit 5 && z.testBit 2)]
  rw [rect (x.testBit 3 && z.testBit 0 ^^ z.testBit 3 && x.testBit 0)]
  exact rect _ _ _ _

theorem addCross (x y z : Nat) : cross x (y ^^^ z) = (cross x y ^^ cross x z) := by
  rw [crossSym,crossAdd, crossSym y x,crossSym z x]

/-- Symplectic transvection over the two-element field. -/
def tau (v x : Nat) := if cross x v then x ^^^ v else x

theorem invol (v x : Nat) : tau v (tau v x) = x := by
  unfold tau
  by_cases h : cross x v = true <;> simp [h,crossAdd,crossSelf,Nat.xor_assoc]

theorem sympl (v : Nat) (hv : v < 64) : Isometry (tau v) := by
  constructor
  · intro x hx
    unfold tau; split
    · exact Nat.xor_lt_two_pow (n:=6) hx hv
    · exact hx
  · simp [tau,cross]
  · intro x y _ _ e
    simpa [invol] using congrArg (tau v) e
  · intro x y _ _
    unfold tau
    rw [crossAdd]
    cases cross x v <;> cases cross y v <;> simp <;> try ac_rfl
    rw [show x ^^^ v ^^^ (y ^^^ v) = (x ^^^ y) ^^^ (v ^^^ v) by ac_rfl]; simp
  · intro x y _ _
    unfold tau
    cases e : cross x v <;> cases f : cross y v <;>
      simp [crossAdd,addCross,crossSelf,crossSym v y,f,e]

/-- A word in transvections. -/
def applyWord : List Nat → Nat → Nat
  | [], x => x
  | v::vs, x => applyWord vs (tau v x)

theorem wordIsometry {vs : List Nat} (h : ∀ v ∈ vs, v < 64) : Isometry (applyWord vs) := by
  induction vs with
  | nil => exact identity
  | cons v vs ih =>
    simp only [List.forall_mem_cons] at h
    exact (ih h.2).comp (sympl _ h.1)

end Klein.Witt
