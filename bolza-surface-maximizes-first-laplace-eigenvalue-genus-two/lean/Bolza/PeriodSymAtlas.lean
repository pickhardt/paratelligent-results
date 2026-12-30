import PeriodSymLifts
import Mathlib.Analysis.Analytic.Constructions

/-! The two smooth affine charts of the odd degree double cover.
In reciprocal coordinates s = 1/x and v = y/x³ the equation is
v² = s − s⁵. There is just one added point, with s = v = 0. -/
namespace Bolza.PeriodSym.Curve
noncomputable section
open Filter Topology
set_option maxHeartbeats 1600000

abbrev Coord := ℂ × ℂ

def reciprocal (z : Coord) : Coord := (1/z.1,z.2/z.1^3)

theorem reciprocal_twice {z : Coord} (hx : z.1 ≠ 0) :
    reciprocal (reciprocal z) = z := by
  apply Prod.ext <;> simp [reciprocal,hx]

theorem reciprocal_analytic {z : Coord} (hx : z.1 ≠ 0) :
    AnalyticAt ℂ reciprocal z := by
  exact (analyticAt_const.fun_div analyticAt_fst hx).prod
    (analyticAt_snd.fun_div (analyticAt_fst.pow 3) (pow_ne_zero _ hx))

/-- The Boolean selects the finite chart or the chart at infinity. -/
inductive Coordinates : Bool → Point → Coord → Prop
  | base (p : Affine) : Coordinates false (some p) (p.x,p.y)
  | pole : Coordinates true none (0,0)
  | other (p : Affine) (h : p.x ≠ 0) : Coordinates true (some p) (reciprocal (p.x,p.y))

namespace Coordinates

theorem equation {i : Bool} {p : Point} {z : Coord} (h : Coordinates i p z) :
    z.2^2 = if i then -P z.1 else P z.1 := by
  cases h with
  | base p => exact p.equation
  | pole => norm_num [P]
  | other p h =>
    change (p.y/p.x^3)^2 = -P (1/p.x)
    rw [div_pow,p.equation]
    unfold P
    field_simp
    first | ring1 | left; ring1

theorem unique {i : Bool} {p q : Point} {z : Coord}
    (hp : Coordinates i p z) (hq : Coordinates i q z) : p = q := by
  have aux : ∀ (j : Bool) (a : Point) (t : Coord), Coordinates j a t →
      Option.map (fun r => (r.x,r.y)) a =
        if j then (if t.1 = 0 then none else some (reciprocal t)) else some t := by
    intro j a t h
    cases h with
    | base p => simp
    | pole => simp
    | other p h =>
      have ne : (reciprocal (p.x,p.y)).1 ≠ 0 := one_div_ne_zero h
      simp [ne,reciprocal_twice (z := (p.x,p.y)) h]
  have e := (aux _ _ _ hp).trans (aux _ _ _ hq).symm
  cases p <;> cases q <;> simp at e ⊢
  exact Affine.ext e.1 e.2

/-- At least one partial derivative of the plane equation is nonzero.
The sign of the equation is immaterial for this test. -/
theorem nonsingular {i : Bool} {p : Point} {z : Coord} (h : Coordinates i p z) :
    2*z.2 ≠ 0 ∨ 5*z.1^4-1 ≠ 0 := by
  by_cases hz : z.2 = 0
  · right
    have k : P z.1 = 0 := by
      have e := h.equation
      rw [hz,zero_pow (by decide : 2 ≠ 0)] at e
      split at e <;> simpa using e.symm
    have r : z.1 * (z.1^4-1) = 0 := by rw [← k]; unfold P; ring
    rcases mul_eq_zero.mp r with hx|hx
    · norm_num [hx]
    · norm_num [sub_eq_zero.mp hx]
  · exact Or.inl (mul_ne_zero two_ne_zero hz)

end Coordinates

/-- At each point an ambient analytic map in the source coordinates
agrees with the map in the target chart on a full neighborhood in the curve. -/
def AnalyticLiftAt (F : Point → Point) (p : Point) : Prop :=
  ∃ (i j : Bool) (x : Coord) (A : Coord → Coord),
    Coordinates i p x ∧ AnalyticAt ℂ A x ∧
    ∀ᶠ z in 𝓝 x, ∀ q, Coordinates i q z → Coordinates j (F q) (A z)

#print axioms Coordinates.nonsingular
end
end Bolza.PeriodSym.Curve
