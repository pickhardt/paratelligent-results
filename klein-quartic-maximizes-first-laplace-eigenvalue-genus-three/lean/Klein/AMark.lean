import AMarkHeight

/-! # Marking a one-holed torus by based loops

The projective signs and the length and product formulas are derived.
The group, inclusion on homology, classification of primitive words
and the lift of the deck action are geometric inputs. -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

open Handle SpinLift
variable {l : ℕ → ℝ} {u : Cycles l} {Y : Catalog u} {S : Y.Surface}
local infixl:70 " ⬝ " => Axis.mul

structure TorusData (Y : Catalog u) (S : Y.Surface) where
  H : Type
  [group : Group H]
  cycles : Handle.Homology H
  hol : SpinLift.Representation H
  frame : u.Point → Matrix2
  regular : ∀ p, determinant (frame p) = 1
  loop : ℕ → ℝ → H
  inclusion : ∀ i, Interior Y S i → ∀ s, cycles.ab (loop i s) = u.v i
  simple : ∀ i, Interior Y S i → ∀ s, primary (loop i s)
  pair : ∀ i j, Interior Y S i → Interior Y S j → u.surface.meet i j = 1 →
    ∀ s t, u.path i s = u.path j t → generate (loop i s) (loop j t)
  shift : ∀ i, Interior Y S i → ∀ s r,
    move (hol.rho (loop i s)) (move (frame (u.path i s)) (encode (ray r (u.tangent i s)))) =
    move (frame (u.path i s)) (encode (ray (r+l i) (u.tangent i s)))

attribute [local instance] TorusData.group

namespace TorusData
variable (D : TorusData Y S) {i j : ℕ}

theorem projects (hi : Interior Y S i) (s : ℝ) :
    D.cycles.fiber (D.cycles.slope (u.v i)) (D.loop i s) := by
  refine ⟨D.simple i hi s,?_⟩
  rw [← D.inclusion i hi s]
  exact D.cycles.recover _

theorem boost (hi : Interior Y S i) (s : ℝ) :
    signedEq (D.hol.rho (D.loop i s) ⬝ D.frame (u.path i s))
      (D.frame (u.path i s) ⬝ spin (u.tangent i s) (l i / 2)) :=
  axis_lift (D.hol.det _) (D.regular _) (u.speed _ _) (D.shift i hi s)

theorem length (hi : Interior Y S i) :
    D.cycles.height D.hol (D.cycles.slope (u.v i)) = 2*cosh (l i/2) := by
  rw [D.cycles.eval D.hol (D.projects hi 0),trace_eq (D.regular _) (D.boost hi 0)]
  have e : tr (spin (u.tangent i 0) (l i / 2)) = 2 * cosh (l i / 2) := by
    simp only [tr,spin,Axis.boost]
    ring
  rw [e,abs_of_pos (mul_pos two_pos (cosh_pos _))]

theorem product (hi : Interior Y S i) (hj : Interior Y S j) (meet : u.surface.meet i j = 1)
    {s t : ℝ} (p : u.path i s = u.path j t) {e : ℝ} (sgn : e = 1 ∨ e = -1) :
    |tr (spin (u.tangent i s) (l i/2) ⬝ spin (u.tangent j t) (e*(l j/2)))| =
      D.cycles.height D.hol (if e = 1 then D.cycles.slope (u.v i) + D.cycles.slope (u.v j)
        else D.cycles.slope (u.v i) - D.cycles.slope (u.v j)) := by
  have gen := D.pair i j hi hj meet s t p
  have a := D.boost hi s
  have b := D.boost hj t
  rw [p] at a
  rcases sgn with rfl | rfl
  · rw [if_pos rfl,one_mul,D.cycles.sum_value D.hol gen (D.projects hi s) (D.projects hj t)]
    exact (trace_eq (D.regular _) (compose a b)).symm
  · rw [if_neg (by norm_num),neg_one_mul,D.cycles.sub_value D.hol gen (D.projects hi s) (D.projects hj t)]
    exact (trace_eq (D.regular _) (compose a (D.hol.spin_inverse (u.speed j t) b))).symm

def marking : Marking Y S where
  A := D.cycles.ab D.cycles.a
  B := D.cycles.ab D.cycles.b
  symp := D.cycles.orientation
  v i := D.cycles.slope (u.v i)
  homology i hi := (D.inclusion i hi 0).symm.trans (D.projects hi 0).2
  height := D.cycles.height D.hol
  rev := D.cycles.invariant D.hol
  length _ hi := D.length hi
  product _ _ hi hj meet _ _ p _ sgn := D.product hi hj meet p sgn

#print axioms marking
end TorusData
end
end Klein.Spline.Deck.Patches.Window

