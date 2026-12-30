import ARecenter
import ANeighborhood

/-! Translating an axis with a period of its projected geodesic. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Anchored
variable (a) (m : Marks C i j k) (w : List Arc)
def element : D.Γ := a.sheets.word m w
open Classical in
def index : Option ℕ :=
  if a.element m w = 1 then none else some (D.root (a.element m w))
def small (b : Bool) := a.index m (m.tri b)
def large := a.index m m.six.reverse
def labels := labels3 (a.small m) (a.large m)

theorem trivial : a.index m w = none ↔ a.element m w = 1 := by
  unfold index
  split <;> simp_all

theorem read {b : ℕ} : a.index m w = some b ↔
    a.element m w ≠ 1 ∧ D.root (a.element m w) = b := by
  unfold index
  split <;> simp_all
end Anchored

namespace Frames
variable (J)
def Shift (i : ℕ) (g : D.Γ) (d : ℝ) :=
  ∀ r, (J.T g).L (a.coding.lifted i r) = a.coding.lifted i (r+d)

theorem axis (i : ℕ) : J.Shift i (D.axis i) (l i) := by
  intro r
  rw [J.act]
  exact (a.coding.translate i r).symm

include J
theorem axis_lor (i : ℕ) (s t : ℝ) :
    lor (a.coding.lifted i s) (a.coding.lifted i t) = cosh (s-t) := by
  change lor (a.frame _ _) (a.frame _ _) = _
  rw [←J.frame,←J.frame,(J.F _).inner]
  have u := C.speed i 0
  simp only [Lifted.unit,Lifted.dot] at u
  simp only [lor,ray,Lifted.dot,cosh_sub]
  linear_combination -sinh s*sinh t*u

theorem inject (i : ℕ) : Function.Injective (a.coding.lifted i) := by
  intro r s h
  have e := J.axis_lor i r s
  rw [h,(a.coding.plane i s).1] at e
  by_contra n
  have b : 1 < cosh (r-s) := by
    rw [←cosh_zero,cosh_lt_cosh,abs_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr n)
  exact b.ne e

theorem equal {g h : D.Γ} {t : ℝ} (e : J.Shift i g t) (f : J.Shift i h t) : g = h := by
  have d := (e 0).trans (f 0).symm
  rw [J.act,J.act] at d
  exact a.identify.injective (a.free _ (a.coding.plane i 0) d)

namespace Shift
variable {J} {d e : ℝ}

theorem zero : J.Shift i 1 0 := fun r => by rw [J.one,add_zero]

theorem mul {h : D.Γ} (u : J.Shift i g d) (v : J.Shift i h e) :
    J.Shift i (g*h) (d+e) := by
  intro r
  rw [J.mul,v,u,show r+e+d=r+(d+e) by ring]

theorem inv (u : J.Shift i g d) : J.Shift i g⁻¹ (-d) := by
  intro r
  apply (J.T g).L.injective
  rw [←J.mul,mul_inv_cancel,J.one,u,neg_add_cancel_right]

theorem zpow (u : J.Shift i g d) (k : ℤ) : J.Shift i (g^k) (k*d) := by
  induction k using Int.induction_on with
  | hz => simpa using (zero (i:=i) (J:=J))
  | hp k h => simpa [zpow_add,add_mul] using h.mul u
  | hn k h => simpa [sub_eq_add_neg,zpow_add,add_mul] using h.mul u.inv

theorem unique (u : J.Shift i g d) (v : J.Shift i g e) : d = e := by
  exact add_left_cancel (J.inject i ((u 0).symm.trans (v 0)))

theorem same (u : J.Shift i g d) (r : ℝ) : C.path i (r+d) = C.path i r := by
  rw [←a.coding.over,←u,←a.coding.over i r]
  exact J.over _ _ (a.coding.plane i r)

#print axioms unique
end Shift
end Frames
end
end Klein.Pants.Weave.Paving

