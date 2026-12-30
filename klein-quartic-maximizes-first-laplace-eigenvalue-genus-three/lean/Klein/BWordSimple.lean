import BWordSides
/-! An isometry acting on the axis cannot act as a reflection since it
would fix its midpoint. Return times of an embedded boundary then rule
out any self-intersection within one primitive period. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Frames
theorem dist (J : Frames a) {r s t u : ℝ}
    (e : (J.T g).L (a.coding.lifted i r) = a.coding.lifted i s)
    (f : (J.T g).L (a.coding.lifted i t) = a.coding.lifted i u) :
    r-t = s-u ∨ r-t = -(s-u) := by
  have z := (J.T g).inner (a.coding.lifted i r) (a.coding.lifted i t)
  rw [e,f,J.axis_lor,J.axis_lor] at z
  have b := le_antisymm (cosh_le_cosh.mp z.ge) (cosh_le_cosh.mp z.le)
  rcases le_total 0 (r-t) with x|x <;> rcases le_total 0 (s-u) with y|y
  · left; rwa [abs_of_nonneg x,abs_of_nonneg y] at b
  · right; rwa [abs_of_nonneg x,abs_of_nonpos y] at b
  · right; rw [abs_of_nonpos x,abs_of_nonneg y] at b; linarith
  · left; rw [abs_of_nonpos x,abs_of_nonpos y] at b; linarith

namespace Bank
variable (B : J.Bank i k)
include B
theorem slide {r s : ℝ}
    (e : (J.T g).L (a.coding.lifted i r) = a.coding.lifted i s) :
    J.Shift i g (s-r) := by
  by_cases q : s = r
  · rw [q,J.act] at e
    rw [q,sub_self,a.fixed (a.coding.plane i r) e]
    exact Shift.zero
  obtain ⟨u,hu⟩ := B.preserves e ((s+r)/2)
  have v : u ≠ (s+r)/2 := by
    intro x
    rw [x,J.act] at hu
    rw [a.fixed (a.coding.plane i _) hu,J.one] at e
    exact q (J.inject i e).symm
  have m : u = (s+r)/2 + (s-r) := by
    rcases J.dist e hu with h|h
    · linarith
    · exact (v (by linarith)).elim
  intro t
  obtain ⟨w,hw⟩ := B.preserves e t
  rw [hw]
  apply congrArg (a.coding.lifted i)
  rcases J.dist e hw with h|h
  · linarith
  rcases J.dist hu hw with z|z
  · linarith
  exact (q (by linarith)).elim

theorem simple (hk : 0 < k) : C.surface.simple i := by
  intro r hr s hs e
  have eq := (a.coding.over i r).trans (e.trans (a.coding.over i s).symm)
  obtain ⟨u,h⟩ := C.orbit _ _ _ (a.coding.plane i r) (a.coding.plane i s) eq
  obtain ⟨g,rfl⟩ := a.identify.surjective u
  have move : (J.T g).L (a.coding.lifted i r) = a.coding.lifted i s := (J.act _ _).trans h
  obtain ⟨z,hz⟩ := B.lattice (B.slide move) hk
  rw [B.once hk,Nat.cast_one,one_mul] at hz
  rcases lt_trichotomy z 0 with n|n|n
  · have y : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith only [hz,hr.2,hs.1,mul_le_mul_of_nonneg_right y (C.positiveLength i).le]
  · simp only [n,Int.cast_zero,zero_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  · have y : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith only [hz,hr.1,hs.2,mul_le_mul_of_nonneg_right y (C.positiveLength i).le]

#print axioms simple
end Bank
end Frames
end
end Klein.Pants.Weave.Paving

