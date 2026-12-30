import QIInterpolation

/-! Restriction to the five lines gives an affine multiplier in their slope.
Restriction in the other direction forces its linear term to vanish. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 30000
namespace Pencil

def mixed (p q : Triple) :=
  3 * (p 0^2 * q 0 * q 1 + p 0 * q 0^2 * p 1 +
    p 1^2 * q 1 * q 2 + p 1 * q 1^2 * p 2 +
    p 2^2 * q 2 * q 0 + p 2 * q 2^2 * p 0)

theorem expand (u v : Triple) (z : ℂ) :
    klein (u + z • v) = poly (klein u) (dK u v) (mixed u v) (dK v u) (klein v) z := by
  simp [klein,dK,kleinGrad,mixed,poly,Fin.sum_univ_three]
  ring

def X : Triple := ![1,0,0]
def Y : Triple := ![0,-1,0]
def Z : Triple := ![0,0,1]

theorem equation (t z : ℂ) : klein (X + t • Y + z • Z) = line t z := by
  simp [X,Y,Z,klein,line]
  ring

theorem linear (p u v : Triple) (t : ℂ) :
    dK p (u + t • v) = dK p u + dK p v * t := by
  simp [dK,Fin.sum_univ_three]
  ring

variable (A : M) (pres : ∀ p : Triple, klein p = 0 → klein (paint A p) = 0)

include pres
theorem vertical {t : ℂ} (ht : good t) (z : ℂ) :
    klein (paint A (X + t • Y + z • Z)) =
    (dK (paint A Z) (paint A X) + dK (paint A Z) (paint A Y)*t) * line t z := by
  have f (s : ℂ) (hs : line t s = 0) :=
    pres (X + t • Y + s • Z) ((equation t s).trans hs)
  have vz : klein (paint A Z) = 0 := pres Z (by simp [klein,Z])
  simp only [paint_add,paint_smul,expand (paint A X + t • paint A Y) (paint A Z),vz,
    linear] at f ⊢
  exact cubic ht f z

theorem horizontal (z : ℂ) :
    dK (paint A Z) (paint A Y) * z = 0 ∧
    ∀ t : ℂ, klein (paint A (X + t • Y + z • Z)) =
      (dK (paint A Z) (paint A X) + dK (paint A Z) (paint A Y)*t) * line t z := by
  let u := paint A (X + z • Z)
  let v := paint A Y
  let a := dK (paint A Z) (paint A X)
  let b := dK (paint A Z) (paint A Y)
  have ev : klein v = 0 := pres Y (by simp [Y,klein])
  have k (t : ℂ) : klein (paint A (X + t • Y + z • Z)) - (a+b*t)*line t z =
      poly (klein u-a*z^3) (dK u v+a-b*z^3) (mixed u v+b) (dK v u+a*z) (b*z) t := by
    rw [add_right_comm X,paint_add,paint_smul]
    change klein (u + t • v) - (a+b*t)*line t z = _
    rw [expand,ev]
    unfold poly line
    ring
  have g := interpolate (a:=klein u-a*z^3) (b:=dK u v+a-b*z^3)
    (c:=mixed u v+b) (d:=dK v u+a*z) (e:=b*z) (fun t ht => by
      rw [← k t]
      exact sub_eq_zero.mpr (vertical A pres ht z))
  exact ⟨g.1, fun t => sub_eq_zero.mp ((k t).trans (g.2 t))⟩

theorem affine (t z : ℂ) :
    klein (paint A (X + t • Y + z • Z)) =
      dK (paint A Z) (paint A X) * klein (X + t • Y + z • Z) := by
  have e := (horizontal A pres 1).1
  rw [mul_one] at e
  rw [(horizontal A pres z).2 t,e,zero_mul,add_zero,equation]

#print axioms affine
end Pencil
end
end Klein.Stability.Symmetry.Canonical
