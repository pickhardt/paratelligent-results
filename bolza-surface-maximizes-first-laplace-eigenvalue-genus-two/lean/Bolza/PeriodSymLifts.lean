import PeriodSymCurve
import Mathlib.Data.Real.Sqrt

/-! Explicit lifts to the Bolza equation. A point at infinity is adjoined
to y² = x⁵ − x. The second lift exchanges that point with (1,0).
All unbranched fibers are handled with both values of y. -/
namespace Bolza.PeriodSym.Curve
noncomputable section
open Complex (I)
set_option maxHeartbeats 1300000

@[ext] structure Affine where
  x : ℂ
  y : ℂ
  equation : y^2 = P x

abbrev Point := Option Affine

def root : Affine := ⟨1,0,by norm_num [P]⟩

/-- The coefficient multiplying y in the lift of the turn. -/
def ζ : ℂ := (1+I) / (Real.sqrt 2 : ℂ)
def κ : ℂ := (Real.sqrt 8 : ℂ)

theorem ζ_sq : ζ^2 = I := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  rw [ζ, div_pow,h,add_sq,Complex.I_sq]
  ring

theorem κ_sq : κ^2 = 8 := by
  unfold κ
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8))

theorem ζ_ne : ζ ≠ 0 := by
  intro h
  have e := ζ_sq
  rw [h,zero_pow (by decide : 2 ≠ 0)] at e
  exact Complex.I_ne_zero e.symm

theorem κ_ne : κ ≠ 0 := by
  intro h
  have e := κ_sq
  rw [h] at e
  norm_num at e

def turnPoint (p : Affine) : Affine :=
  ⟨spin p.x,ζ*p.y,by rw [mul_pow,ζ_sq,p.equation,spin_poly]⟩

def backPoint (p : Affine) : Affine :=
  ⟨p.x/I,p.y/ζ,by
    have h := spin_poly (p.x/I)
    rw [spin,mul_div_cancel₀ _ Complex.I_ne_zero] at h
    rw [div_pow,ζ_sq,p.equation,h,mul_div_cancel_left₀ _ Complex.I_ne_zero]⟩

def rotation : Affine ≃ Affine where
  toFun := turnPoint
  invFun := backPoint
  left_inv p := by
    ext <;> simp only [backPoint,turnPoint,spin,
      mul_div_cancel_left₀ _ Complex.I_ne_zero,mul_div_cancel_left₀ _ ζ_ne]
  right_inv p := by
    ext <;> simp only [backPoint,turnPoint,spin,
      mul_div_cancel₀ _ Complex.I_ne_zero,mul_div_cancel₀ _ ζ_ne]

def spinLift : Point ≃ Point := Equiv.optionCongr rotation

def partner (p : Affine) (hx : p.x ≠ 1) : Affine :=
  ⟨swap p.x,κ*p.y/(p.x-1)^3,by
    rw [div_pow,mul_pow,κ_sq,p.equation,swap_poly (sub_ne_zero.mpr hx),← pow_mul]⟩

theorem diff {u : ℂ} (hu : u ≠ 1) : swap u - 1 = 2/(u-1) := by
  have := sub_ne_zero.mpr hu
  unfold swap
  field_simp
  ring

theorem partner_ne (p : Affine) (h : p.x ≠ 1) : (partner p h).x ≠ 1 :=
  sub_ne_zero.mp (by
    change swap p.x - 1 ≠ 0
    rw [diff h]
    exact div_ne_zero two_ne_zero (sub_ne_zero.mpr h))

theorem partner_partner (p : Affine) (h : p.x ≠ 1) :
    partner (partner p h) (partner_ne p h) = p := by
  have hx := sub_ne_zero.mpr h
  apply Affine.ext
  · change (swap p.x+1)/(swap p.x-1) = p.x
    rw [diff h]
    unfold swap
    field_simp
  · change κ*(κ*p.y/(p.x-1)^3)/(swap p.x-1)^3 = p.y
    rw [diff h,← mul_div_assoc,← mul_assoc,← sq,κ_sq]
    field_simp
    ring

theorem eq_root (p : Affine) (h : p.x = 1) : p = root := by
  apply Affine.ext
  · exact h
  · have e := p.equation
    rw [h] at e
    change p.y = 0
    simpa [P] using e

open Classical in
def exchange : Point → Point
  | none => some root
  | some p => if h : p.x = 1 then none else some (partner p h)

theorem involutive : Function.Involutive exchange := by
  intro a
  cases a with
  | none => simp [exchange,root]
  | some p =>
    by_cases h : p.x = 1
    · rw [exchange,dif_pos h,exchange,eq_root p h]
    · rw [exchange,dif_neg h,exchange,dif_neg (partner_ne p h),partner_partner]

def swapLift : Point ≃ Point := ⟨exchange,exchange,involutive,involutive⟩

/-- The abscissas of the two lifted transformations on the chart. -/
theorem lift_formula (p : Affine) (h : P p.x ≠ 0) :
    spinLift (some p) = some (turnPoint p) ∧ (turnPoint p).x = spin p.x ∧
    ∃ r, swapLift (some p) = some r ∧ r.x = swap p.x := by
  have h1 := sub_ne_zero.mp (regular h)
  refine ⟨rfl,rfl,partner p h1,?_,rfl⟩
  change exchange (some p) = some (partner p h1)
  rw [exchange,dif_neg h1]

#print axioms spinLift
#print axioms swapLift
#print axioms lift_formula
end
end Bolza.PeriodSym.Curve
