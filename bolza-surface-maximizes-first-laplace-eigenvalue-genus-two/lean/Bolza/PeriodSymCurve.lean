import PeriodSymProducts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp

/-! Compute the action on quadratic differential coefficients on the
unbranched chart y² = x⁵ − x. The pullback includes the derivative
squared. Both actions commute with changing the sign of y. -/
namespace Bolza.PeriodSym.Curve
noncomputable section
set_option maxHeartbeats 1450000
open Complex (I)

def P (u : ℂ) := u^5 - u
def spin (u : ℂ) := I*u
def swap (u : ℂ) := (u+1)/(u-1)

theorem spin_poly (u : ℂ) : P (spin u) = I*P u := by
  unfold P spin
  rw [mul_pow,show I^5 = I by rw [pow_succ,Complex.I_pow_four,one_mul]]
  ring

theorem regular {u : ℂ} (h : P u ≠ 0) : u-1 ≠ 0 := by
  intro hu
  apply h
  simp [P,sub_eq_zero.mp hu]

theorem swap_poly {u : ℂ} (hu : u-1 ≠ 0) : P (swap u) = 8*P u/(u-1)^6 := by
  unfold P swap
  field_simp
  ring

theorem spin_ne {u : ℂ} (h : P u ≠ 0) : P (spin u) ≠ 0 := by
  rw [spin_poly]
  exact mul_ne_zero Complex.I_ne_zero h

theorem swap_ne {u : ℂ} (h : P u ≠ 0) : P (swap u) ≠ 0 := by
  rw [swap_poly (regular h)]
  exact div_ne_zero (mul_ne_zero (by norm_num) h) (pow_ne_zero _ (regular h))

theorem spin_deriv (u : ℂ) : deriv spin u = I := by
  simpa only [mul_one] using ((hasDerivAt_id' u).const_mul I).deriv

theorem swap_deriv {u : ℂ} (hu : u-1 ≠ 0) : deriv swap u = -2/(u-1)^2 := by
  have a := (hasDerivAt_id' u).add_const 1
  have b := (hasDerivAt_id' u).sub_const 1
  exact (a.div b hu).deriv.trans (by ring)

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- On the dense unbranched chart, evaluation separates differentials.
The common coefficient A allows any shared normalization of the monic
one-forms. The two maps t and m are the isometric pullbacks. -/
structure Chart (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  x : Q
  y : Q
  z : Q
  A : ℂ
  eval : ℂ → Q →ₗ[ℂ] ℂ
  separate : ∀ r s : Q, (∀ u, P u ≠ 0 → eval u r = eval u s) → r = s
  ex : ∀ u, P u ≠ 0 → eval u x = A/P u
  ey : ∀ u, P u ≠ 0 → eval u y = u*(A/P u)
  ez : ∀ u, P u ≠ 0 → eval u z = u^2*(A/P u)
  t : Q →ₗᵢ[ℂ] Q
  m : Q →ₗᵢ[ℂ] Q
  pullT : ∀ (q : Q) u, P u ≠ 0 → eval u (t q) = deriv spin u ^ 2 * eval (spin u) q
  pullM : ∀ (q : Q) u, P u ≠ 0 → eval u (m q) = deriv swap u ^ 2 * eval (swap u) q

namespace Chart
variable (c : Chart Q)

private theorem spin_scale {u : ℂ} (hu : P u ≠ 0) :
    deriv spin u ^ 2 * (c.A/P (spin u)) = I*(c.A/P u) := by
  rw [spin_deriv,spin_poly]
  have i := Complex.I_ne_zero
  field_simp
  rw [mul_mul_mul_comm I c.A I, Complex.I_mul_I,neg_one_mul]

private theorem swap_scale {u : ℂ} (hu : P u ≠ 0) :
    deriv swap u ^ 2 * (c.A/P (swap u)) = (u-1)^2/2 * (c.A/P u) := by
  have h := regular hu
  rw [swap_deriv h,swap_poly h]
  field_simp
  ring

theorem turn_x : c.t c.x = I • c.x := by
  apply c.separate
  intro u hu
  rw [c.pullT _ _ hu,c.ex _ (spin_ne hu),map_smul,smul_eq_mul,c.ex _ hu,c.spin_scale hu]

theorem turn_y : c.t c.y = (-1:ℂ) • c.y := by
  apply c.separate
  intro u hu
  rw [c.pullT _ _ hu,c.ey _ (spin_ne hu),map_smul,smul_eq_mul,c.ey _ hu,
    mul_left_comm (deriv spin u ^ 2),c.spin_scale hu]
  unfold spin
  rw [mul_mul_mul_comm, Complex.I_mul_I]

theorem turn_z : c.t c.z = (-I) • c.z := by
  apply c.separate
  intro u hu
  rw [c.pullT _ _ hu,c.ez _ (spin_ne hu),map_smul,smul_eq_mul,c.ez _ hu,
    mul_left_comm (deriv spin u ^ 2),c.spin_scale hu]
  unfold spin
  rw [mul_pow,Complex.I_sq]
  ring

theorem mix_x : (2:ℂ) • c.m c.x = c.x + (-2:ℂ) • c.y + c.z := by
  apply c.separate
  intro u hu
  rw [map_smul,smul_eq_mul,c.pullM _ _ hu,c.ex _ (swap_ne hu),c.swap_scale hu,
    map_add,map_add,map_smul,smul_eq_mul,c.ex _ hu,c.ey _ hu,c.ez _ hu]
  ring

theorem mix_z : (2:ℂ) • c.m c.z = c.x + (2:ℂ) • c.y + c.z := by
  apply c.separate
  intro u hu
  rw [map_smul,smul_eq_mul,c.pullM _ _ hu,c.ez _ (swap_ne hu),
    mul_left_comm (deriv swap u ^ 2),c.swap_scale hu,
    map_add,map_add,map_smul,smul_eq_mul,c.ex _ hu,c.ey _ hu,c.ez _ hu]
  have h := regular hu
  unfold swap
  field_simp
  ring

def products : Products Q :=
  ⟨c.x,c.y,c.z,c.t,c.m,c.turn_x,c.turn_y,c.turn_z,c.mix_x,c.mix_z⟩

#print axioms products
end Chart
end
end Bolza.PeriodSym.Curve
