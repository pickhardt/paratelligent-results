import Bolza

/-! # From Newton products to shifted polynomials

The Newton basis has successive factors `x+a(a+1)`. The integer transform
below substitutes `x = z + u/v` and clears one factor of `v` per entry,
including the constant term. The same scale on all coefficients makes
the comparison with the sign certificates an equality of integer lists.
-/
namespace Bolza.Crossing
open Signs

noncomputable def newton (a : ℕ) : List ℤ → ℝ → ℝ
  | [], _ => 0
  | b :: l, x => (b:ℝ) + (x+(a:ℝ)*(a+1)) * newton (a+1) l x

/-- Coefficients of `c + (u+v*z)*P(z)` in ascending order. -/
def linearStep (u v c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: p => (c+u*a) :: linearStep u v (v*a) p

/-- Cleared coefficients after translating the polynomial by `u/v`. -/
def shift (a : ℕ) (u : ℤ) (v : ℕ) : List ℤ → List ℤ
  | [] => []
  | b :: l => linearStep (u+v*(a:ℤ)*(a+1)) v ((v:ℤ)^(l.length+1)*b)
      (shift (a+1) u v l)

theorem linearStep_eval (u v c : ℤ) (p : List ℤ) (z : ℝ) :
    ev (linearStep u v c p) z 1 = c + (u+v*z) * ev p z 1 := by
  induction p generalizing c with
  | nil => simp [ev, linearStep]
  | cons b p ih =>
    rw [linearStep, ev, one_pow, ih, ev, one_pow]
    push_cast
    ring

theorem scale_eval (c : ℤ) (p : List ℤ) (z : ℝ) :
    ev (p.map (fun b => c*b)) z 1 = c * ev p z 1 := by
  induction p with
  | nil => simp [ev]
  | cons b p ih =>
    rw [List.map_cons, ev, one_pow, ih, ev, one_pow]
    push_cast
    ring

theorem shift_eval (a : ℕ) (u : ℤ) (v : ℕ) (l : List ℤ) (x : ℝ) (hv : 0 < v) :
    ev (shift a u v l) (x-u/v) 1 = (v:ℝ)^l.length * newton a l x := by
  have h : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  induction l generalizing a with
  | nil => simp [ev, shift, newton]
  | cons b l ih =>
    rw [shift, linearStep_eval, ih, newton, List.length_cons]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- An exact coefficient check implies equality of the two functions,
including at points below the positivity threshold. -/
theorem shift_eq (l p : List ℤ) (m u : ℤ) (v : ℕ) (hv : 0 < v)
    (h : shift 0 u v l = p.map (fun b => (v:ℤ)^l.length * m * b)) :
    poly p m ((u:ℝ)/v) = newton 0 l := by
  funext x
  have e := shift_eval 0 u v l x hv
  rw [h, scale_eval] at e
  push_cast at e
  rw [mul_assoc] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hv.ne' : (v:ℝ) ≠ 0)) e

#print axioms shift_eq
end Bolza.Crossing
