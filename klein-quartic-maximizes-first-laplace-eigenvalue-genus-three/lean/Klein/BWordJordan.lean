import BWordBank

/-! Recover the stabilizer of a side using a periodic lift of an
embedded loop. A deck element preserving the side sends a marked
frontier point back to the lifted boundary, hence to an integral
translate of that point. Freeness determines the element itself. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Frames
namespace Stable
variable {s : Space → Bool} {h : D.Γ}
theorem ident : J.Stable s 1 := fun p _ => by rw [J.one]
theorem mul (u : J.Stable s g) (v : J.Stable s h) : J.Stable s (g*h) := by
  intro p hp
  rw [J.mul,u _ (((J.T h).time p).mpr hp),v _ hp]
theorem inv (u : J.Stable s g) : J.Stable s g⁻¹ := by
  intro p hp
  have e := u _ (((J.T g⁻¹).time p).mpr hp)
  rwa [←J.mul,mul_inv_cancel,J.one,eq_comm] at e
theorem zpow (u : J.Stable s g) (m : ℤ) : J.Stable s (g ^ m) := by
  induction m using Int.induction_on with
  | hz => rw [zpow_zero]; exact ident
  | hp n h => simpa only [zpow_add,zpow_one] using h.mul u
  | hn n h => simpa only [sub_eq_add_neg,zpow_add,zpow_neg,zpow_one] using h.mul u.inv
end Stable

def contact (s : Space → Bool) (p : Space) :=
  ∀ b : Bool, p ∈ closure {x | upper x ∧ s x = b}

theorem Stable.contact_map {s : Space → Bool} (h : J.Stable s g) {p : Space}
    (x : contact s p) : contact s ((J.T g).L p) := by
  intro b
  refine closure_mono ?_ (mem_closure_image (J.T g).L.continuous.continuousAt (x b))
  rintro _ ⟨q,⟨hq,e⟩,rfl⟩
  exact ⟨((J.T g).time _).mpr hq,(h _ hq).trans e⟩

structure LiftedSide (J : Frames a) (i k : ℕ) where
  side : Space → Bool
  width : ℝ
  far : ∀ p, upper p → ∀ b : Bool, (if b then width < J.height i p else J.height i p < -width) →
    side p = b
  avoids : ∀ g, ∃ b c : Bool, ∀ p, upper p → side p = b → side ((J.T g).L p) ≠ c
  loop : ℝ → Space
  sheet : ∀ t, upper (loop t)
  atZero : contact side (loop 0)
  boundary : ∀ p, upper p → contact side p → ∃ t, p = loop t
  embedded : ∀ t, C.proj a.origin (loop t) = C.proj a.origin (loop 0) → ∃ z : ℤ, t = z
  period : ∀ t, (J.T (D.axis i ^ k)).L (loop t) = loop (t+1)
  sidePeriod : J.Stable side (D.axis i ^ k)

namespace LiftedSide
variable (P : J.LiftedSide i k)
theorem multiple (m : ℤ) (t : ℝ) :
    (J.T ((D.axis i ^ k)^m)).L (P.loop t) = P.loop (t+m) := by
  induction m using Int.induction_on with
  | hz => rw [zpow_zero,J.one,Int.cast_zero,add_zero]
  | hp n h =>
    rw [add_comm (n:ℤ),zpow_add,zpow_one,J.mul,h,P.period]
    push_cast; ring_nf
  | hn n h =>
    rw [sub_eq_add_neg,add_comm (-(n:ℤ)),zpow_add,zpow_neg,zpow_one,J.mul,h]
    apply (J.T (D.axis i ^ k)).L.injective
    rw [←J.mul,mul_inv_cancel,J.one,P.period]
    push_cast; ring_nf

theorem stabilizer (g : D.Γ) : J.Stable P.side g ↔ ∃ z : ℤ, g = (D.axis i ^ k)^z := by
  constructor
  · intro h
    obtain ⟨t,e⟩ := P.boundary _ (((J.T g).time _).mpr (P.sheet 0)) (h.contact_map P.atZero)
    obtain ⟨z,rfl⟩ := P.embedded t (by rw [←e,J.over _ _ (P.sheet 0)])
    refine ⟨z,?_⟩
    have d := P.multiple z 0
    rw [zero_add] at d
    have f := e.trans d.symm
    rw [J.act,J.act] at f
    exact a.identify.injective (a.free _ (P.sheet 0) f)
  · rintro ⟨z,rfl⟩
    exact P.sidePeriod.zpow z

def bank : J.Bank i k := ⟨P.side,P.width,P.far,P.avoids,P.stabilizer⟩
#print axioms bank
end LiftedSide
end Frames
end
end Klein.Pants.Weave.Paving

