import BWordSimple
import BWordJordan
import BAngleFrames
/-! Index a boundary by the primitive root of its intrinsic step word.
A finite-width side after conjugating to this axis suffices for both
simplicity and the absence of proper powers. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Anchored
variable (a) (J) (m : Marks C i j k) (side : Bool) (w : List Arc)
    (n : ℕ) [NeZero n]

theorem laps_pos (h : g ≠ 1) : 0 < (D.laps g).natAbs := by
  apply Int.natAbs_pos.mpr
  intro e
  obtain ⟨z,hz⟩ := D.power g
  rw [e,zpow_zero,mul_one,mul_inv_cancel] at hz
  exact h hz

theorem unique (h : a.element m w ≠ 1) (b : ℕ) (z : D.Γ) (e : ℤ) (u : Mark.Sign e)
    (q : a.element m w = z * D.axis b ^ e * z⁻¹) : a.index m w = some b :=
  (a.read m w).mpr ⟨h,(congrArg D.root q).trans (D.primitive b z e u)⟩

structure Contour where
  disk : a.element m w = 1 →
    ∃ f : Fan n (m.rotations side w), n = 6 →
      0 < f.area ∧ f.area ≤ Fan.regular (w.map m.width).sum
  bank : a.element m w ≠ 1 →
    Nonempty (J.LiftedSide (D.root (a.element m w)) (D.laps (a.element m w)).natAbs)
  frames : a.element m w ≠ 1 →
    Nonempty (Darts.Strip.Lifts m side w n (D.length (a.element m w)))

namespace Contour
variable {a} {J} {m side w n} (u : a.Contour J m side w n)
include u

theorem curve (h : a.element m w ≠ 1) :
    C.surface.simple (D.root (a.element m w)) ∧ (D.laps (a.element m w)).natAbs = 1 := by
  obtain ⟨B⟩ := u.bank h
  exact ⟨B.bank.simple (laps_pos h),B.bank.once (laps_pos h)⟩

theorem core {b : ℕ} (e : a.index m w = some b) :
    C.surface.simple b ∧ (∃ z : D.Γ, a.element m w = z * D.axis b * z⁻¹ ∨
      a.element m w = z * (D.axis b)⁻¹ * z⁻¹) ∧ D.length (a.element m w) = l b := by
  obtain ⟨h,rfl⟩ := (a.read m w).mp e
  obtain ⟨s,k⟩ := u.curve h
  refine ⟨s,?_,by rw [D.period,k,Nat.cast_one,one_mul]⟩
  obtain ⟨z,q⟩ := D.power (a.element m w)
  refine ⟨z,?_⟩
  have f : D.laps (a.element m w) = 1 ∨ D.laps (a.element m w) = -1 :=
    Int.natAbs_eq_natAbs_iff.mp k
  rcases f with t|t
  · left; simpa only [t,zpow_one] using q
  · right; simpa only [t,zpow_neg,zpow_one] using q

def border (u : a.Contour J m side w n) : Border a.sheets m side w n (a.index m w) where
  disk e := ⟨(a.trivial m w).mp e,u.disk ((a.trivial m w).mp e)⟩
  essential b e := by
    obtain ⟨s,c,d⟩ := u.core e
    obtain ⟨r⟩ := u.frames ((a.read m w).mp e).1
    rw [d] at r
    exact ⟨s,c,⟨r.polygon.sides⟩⟩

#print axioms border
end Contour
end Anchored
end
end Klein.Pants.Weave.Paving

