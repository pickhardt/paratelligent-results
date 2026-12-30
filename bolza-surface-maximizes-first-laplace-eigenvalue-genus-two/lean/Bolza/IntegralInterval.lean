import IntegralRule
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Rigorous fixed-point intervals for the triangular eigenfunction integrals.
All endpoints are integers in units of 10⁻⁶⁰. The unbounded interval is
returned on unsupported inverse and square-root inputs.
-/
namespace Bolza.Cub
open Gauss
set_option maxHeartbeats 3000000

inductive Box where
  | all
  | span : ℤ → ℤ → Box
deriving Inhabited

namespace Box
def Holds (x : ℝ) : Box → Prop
  | all => True
  | span a b => (a:ℝ) ≤ den*x ∧ den*x ≤ (b:ℝ)

def point (a : ℤ) := span a a
def plus : Box → Box → Box
  | span a b, span c d => span (a+c) (b+d)
  | _,_ => all

def neg : Box → Box
  | span a b => span (-b) (-a)
  | _ => all

def times : Box → Box → Box
  | span a b, span c d =>
    let ac := a*c
    let ad := a*d
    let bc := b*c
    let bd := b*d
    span (min (min ac ad) (min bc bd) / den)
      (-(-(max (max ac ad) (max bc bd)) / den))
  | _,_ => all

def inv : Box → Box
  | span a b => if 0 < a then span (den*den / b) (-(-(den*den)/a)) else all
  | _ => all

def root : Box → Box
  | span a b => if 0 ≤ a then
      span (Nat.sqrt (den*a).toNat) ((Nat.sqrt (den*b).toNat : ℤ)+1) else all
  | _ => all

theorem dp : 0 < (den:ℝ) := by norm_num [den]
theorem dp' : 0 < den := by decide

theorem atPoint (a : ℤ) : Holds (a / (den:ℝ)) (point a) := by
  have h := dp
  unfold point Holds
  rw [mul_div_cancel₀ _ h.ne']
  exact ⟨le_rfl,le_rfl⟩

variable {x y : ℝ} {u v : Box}

theorem add (a : Holds x u) (b : Holds y v) : Holds (x+y) (plus u v) := by
  cases u <;> cases v <;> simp only [plus,Holds] at *
  push_cast
  constructor <;> linarith

theorem negative (a : Holds x u) : Holds (-x) (neg u) := by
  cases u <;> simp only [neg,Holds] at *
  push_cast
  constructor <;> linarith

theorem floorL (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a/b:ℤ):ℝ) * b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem ceilU (a : ℤ) {b : ℤ} (hb : 0 < b) : (a:ℝ) ≤ ((-(-a/b):ℤ):ℝ) * b := by
  have h := floorL (-a) hb
  push_cast at *
  linarith only [h]

private theorem product_range {r s A B C D : ℝ}
    (h : A ≤ r ∧ r ≤ B) (k : C ≤ s ∧ s ≤ D) :
    min (min (A*C) (A*D)) (min (B*C) (B*D)) ≤ r*s ∧
    r*s ≤ max (max (A*C) (A*D)) (max (B*C) (B*D)) := by
  have line (t : ℝ) :
      min (t*C) (t*D) ≤ t*s ∧ t*s ≤ max (t*C) (t*D) := by
    rcases le_total 0 t with l|l
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left k.1 l),
        le_max_of_le_right (mul_le_mul_of_nonneg_left k.2 l)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left k.2 l),
        le_max_of_le_left (mul_le_mul_of_nonpos_left k.1 l)⟩
  rcases le_total 0 s with l|l
  · exact ⟨min_le_of_left_le ((line A).1.trans (mul_le_mul_of_nonneg_right h.1 l)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right h.2 l).trans (line B).2)⟩
  · exact ⟨min_le_of_right_le ((line B).1.trans (mul_le_mul_of_nonpos_right h.2 l)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right h.1 l).trans (line A).2)⟩

theorem mul (a : Holds x u) (b : Holds y v) : Holds (x*y) (times u v) := by
  cases u <;> cases v <;> simp only [times,Holds] at *
  rename_i A B C D
  have k := product_range a b
  have lo := floorL (min (min (A*C) (A*D)) (min (B*C) (B*D))) dp'
  have hi := ceilU (max (max (A*C) (A*D)) (max (B*C) (B*D))) dp'
  push_cast at lo hi ⊢
  constructor
  · apply le_of_mul_le_mul_right _ dp
    linarith only [lo,k.1]
  · apply le_of_mul_le_mul_right _ dp
    linarith only [hi,k.2]

theorem inverse (a : Holds x u) : Holds x⁻¹ (inv u) := by
  cases u with
  | all => trivial
  | span A B =>
    rw [inv]; split
    · rename_i h
      rw [Holds] at a ⊢
      have ha : (0:ℝ) < A := by exact_mod_cast h
      have hb : 0 < B := by exact_mod_cast ha.trans_le (a.1.trans a.2)
      have hp := dp
      have hx := pos_of_mul_pos_right (ha.trans_le a.1) hp.le
      have t : (den:ℝ)*x⁻¹*(den*x) = den*den := by field_simp; ring
      have lo := floorL (den*den) hb
      have hi := ceilU (den*den) h
      push_cast at lo hi ⊢
      constructor
      · apply le_of_mul_le_mul_right _ (show (0:ℝ)<B by exact_mod_cast hb)
        linarith only [lo,t,mul_le_mul_of_nonneg_left a.2 (show 0 ≤ (den:ℝ)*x⁻¹ by positivity)]
      · apply le_of_mul_le_mul_right _ ha
        linarith only [hi,t,mul_le_mul_of_nonneg_left a.1 (show 0 ≤ (den:ℝ)*x⁻¹ by positivity)]
    · trivial

private theorem sqrt_ok (m : ℤ) (h : 0 ≤ m) :
    (Nat.sqrt m.toNat : ℝ)^2 ≤ m ∧ (m:ℝ) ≤ ((Nat.sqrt m.toNat : ℝ)+1)^2 := by
  have l : (Nat.sqrt m.toNat)^2 ≤ m.toNat := Nat.sqrt_le' _
  have u : m.toNat ≤ (Nat.sqrt m.toNat+1)^2 := (Nat.lt_succ_sqrt' _).le
  have e : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg h
  exact ⟨(show (Nat.sqrt m.toNat : ℝ)^2 ≤ m.toNat by exact_mod_cast l).trans_eq e,
    e.symm.trans_le (by exact_mod_cast u)⟩

theorem sqrt (a : Holds x u) : Holds (Real.sqrt x) (root u) := by
  cases u with
  | all => trivial
  | span A B =>
    rw [root]; split
    · rename_i h
      rw [Holds] at a ⊢
      have ha : (0:ℝ) ≤ A := by exact_mod_cast h
      have hb : 0 ≤ B := by exact_mod_cast ha.trans (a.1.trans a.2)
      have hp := dp
      have hx := nonneg_of_mul_nonneg_right (ha.trans a.1) hp
      have lo := (sqrt_ok (den*A) (mul_nonneg dp'.le h)).1
      have hi := (sqrt_ok (den*B) (mul_nonneg dp'.le hb)).2
      push_cast at lo hi ⊢
      constructor
      · apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt hx]
        linarith only [lo,mul_le_mul_of_nonneg_left a.1 hp.le]
      · apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt hx]
        linarith only [hi,mul_le_mul_of_nonneg_left a.2 hp.le]
    · trivial

end Box
end Bolza.Cub
