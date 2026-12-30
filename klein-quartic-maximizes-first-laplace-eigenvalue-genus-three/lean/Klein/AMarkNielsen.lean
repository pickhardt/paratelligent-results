import AMarkBasis

/-! # Matching the complementary generator of a primitive element

Any two generating pairs span the same integral symplectic lattice.
Keeping the first generator fixed, lift a shear and, if needed, reverse
the second generator. The two resulting bases agree on homology. -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

namespace Handle
variable {H : Type} [Group H] {x y u v : H}

theorem generate.shear (d : generate x u) (n : ℤ) : generate x (x^n*u) := by
  intro P one mul inv a b
  have z (k : ℤ) : P (x^k) := by
    induction k using Int.induction_on with
    | hz => rwa [zpow_zero]
    | hp m h => rw [zpow_add,zpow_one]; exact mul _ _ h a
    | hn m h => rw [sub_eq_add_neg,zpow_add,zpow_neg_one]; exact mul _ _ h (inv _ a)
  apply d P one mul inv a
  simpa only [inv_mul_cancel_left] using mul _ _ (inv _ (z n)) b

theorem generate.flip (d : generate x u) : generate x u⁻¹ := by
  intro P one mul inv a b
  exact d P one mul inv a (by simpa only [inv_inv] using inv _ b)

namespace Homology
variable (D : Homology H)

theorem exponent (x : H) (k : ℤ) (i : Fin 6) : D.ab (x^k) i = k * D.ab x i := by
  induction k using Int.induction_on with
  | hz => simp [D.identity]
  | hp m h =>
    rw [zpow_add,zpow_one,D.add,Pi.add_apply,h]
    ring
  | hn m h =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,D.add,D.reverse,Pi.add_apply,Pi.neg_apply,h]
    ring

theorem unimodular (d : generate x u) : (intersection (D.ab x) (D.ab u)).natAbs = 1 := by
  obtain ⟨p,hp⟩ := D.expansion d D.a
  obtain ⟨q,hq⟩ := D.expansion d D.b
  have a := D.orientation
  rw [hp,hq] at a
  have e : wedge p q * intersection (D.ab x) (D.ab u) = 1 := by
    simp only [intersection,wedge,embed] at *
    linear_combination a
  have f := congrArg Int.natAbs e
  rw [Int.natAbs_mul] at f
  apply Nat.eq_one_of_dvd_one
  exact ⟨(wedge p q).natAbs,by rw [Nat.mul_comm];exact f.symm⟩

theorem adjust (h : generate x u) (k : generate y v) (q : D.ab x = D.ab y) :
    ∃ w, generate y w ∧ D.ab w = D.ab u := by
  obtain ⟨z,hz⟩ := D.expansion k u
  have e : intersection (D.ab x) (D.ab u) = z.2 * intersection (D.ab y) (D.ab v) := by
    rw [q,hz]
    simp only [intersection,embed];ring
  have a := D.unimodular h
  rw [e,Int.natAbs_mul,D.unimodular k,mul_one] at a
  rcases (show z.2 = 1 ∨ z.2 = -1 by omega) with b|b
  · refine ⟨_,k.shear z.1,?_⟩
    ext i
    rw [D.add,hz,Pi.add_apply,D.exponent,embed,b,one_mul]
  · refine ⟨_,k.flip.shear z.1,?_⟩
    ext i
    rw [D.add,hz,Pi.add_apply,D.exponent,D.reverse,Pi.neg_apply,embed,b,neg_one_mul]

#print axioms adjust
end Homology
end Handle
end
end Klein.Spline.Deck.Patches.Window

