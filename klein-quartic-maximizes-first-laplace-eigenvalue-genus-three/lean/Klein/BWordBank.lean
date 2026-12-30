import BWordReturn
import BWordHeight

/-! A lifted embedded boundary separates the sheet into two sides.
Disjoint translates omit one of the four pairs of sides. Choose the
positive side to agree far out with positive signed height. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Frames
def Stable (J : Frames a) (side : Space → Bool) (g : D.Γ) :=
  ∀ p, upper p → side ((J.T g).L p) = side p

structure Bank (J : Frames a) (i k : ℕ) where
  side : Space → Bool
  width : ℝ
  far : ∀ p, upper p → ∀ b : Bool, (if b then width < J.height i p else J.height i p < -width) →
    side p = b
  avoids : ∀ g, ∃ b c : Bool, ∀ p, upper p → side p = b → side ((J.T g).L p) ≠ c
  group : ∀ g, J.Stable side g ↔ ∃ z : ℤ, g = (D.axis i ^ k) ^ z

namespace Bank
variable (B : J.Bank i k) {d : ℝ}

theorem stable (u : J.Shift i g d) (hk : 0 < k) : J.Stable B.side g := by
  obtain ⟨b,c,h⟩ := B.avoids g
  have bc : b ≠ c := by
    intro same
    obtain ⟨t,e,_,v⟩ := J.level i (if b then B.width+1 else -B.width-1)
    have hp := (v 0).1
    apply h _ hp (B.far _ hp b ?_)
    · rw [←same]
      apply B.far _ (((J.T g).time _).mpr hp) b
      rw [u.preserve,(v 0).2]
      cases b <;> simp
    · rw [(v 0).2]
      cases b <;> simp
  have step (p : Space) (hp : upper p) (he : B.side p = b) :
      B.side ((J.T g).L p) = b := by
    have j := h p hp he
    exact (show ∀ b c v : Bool, b ≠ c → v ≠ c → v = b by decide) _ _ _ bc j
  have iter (p : Space) (hp : upper p) (he : B.side p = b) (n : ℕ) :
      B.side ((J.T (g^n)).L p) = b := by
    induction n with
    | zero => rwa [pow_zero,J.one]
    | succ n ih =>
      rw [pow_succ',J.mul]
      exact step _ (((J.T _).time _).mpr hp) ih
  obtain ⟨n,z,pos,period⟩ := u.returns
  have hper : J.Stable B.side (g^(n*k)) := by
    apply (B.group _).mpr
    refine ⟨z,?_⟩
    rw [pow_mul,period,←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]
  intro p hp
  by_cases e : B.side p = b
  · exact (step _ hp e).trans e.symm
  have ne : B.side ((J.T g).L p) ≠ b := by
    intro q
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (mul_pos pos hk).ne'
    have x := iter _ (((J.T g).time _).mpr hp) q r
    have y := hper p hp
    rw [hr,pow_succ,J.mul,x] at y
    exact e y.symm
  exact (show ∀ b c v : Bool, b ≠ c → v ≠ c → v = b by decide) _ _ _ e ne

include B
theorem lattice (u : J.Shift i g d) (hk : 0 < k) : ∃ z : ℤ, d = (k:ℝ)*z*l i := by
  obtain ⟨z,rfl⟩ := (B.group g).mp (B.stable u hk)
  refine ⟨z,?_⟩
  rw [←zpow_natCast,←zpow_mul] at u
  simpa only [Int.cast_mul,Int.cast_natCast] using u.unique ((J.axis i).zpow ((k:ℤ)*z))

theorem once (hk : 0 < k) : k = 1 := by
  obtain ⟨z,hz⟩ := B.lattice (J.axis i) hk
  have e : (k:ℝ)*z = 1 :=
    mul_right_cancel₀ (C.positiveLength i).ne' (by rw [one_mul,hz.symm])
  have v : (k:ℤ)*z = 1 := by exact_mod_cast e
  rcases Int.eq_one_or_neg_one_of_mul_eq_one v with h|h <;> omega

#print axioms once
end Bank
end Frames
end
end Klein.Pants.Weave.Paving

