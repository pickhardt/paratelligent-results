import ChartNorm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Convert
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Polynomial data for the two normalized Rankin–Cohen brackets.
The primes on the quintic and the accessory quadratic are ordinary
complex derivatives. We use explicit polynomial representatives. -/
namespace Bolza
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def Quintic.n2 (p : Quintic) : ℂ :=
  4032*p.σ*p.υ - (100.8:ℝ)*p.σ*p.c + 2016*p.τ^2 +
    (75.6:ℝ)*p.τ*p.b - (23.76:ℝ)*p.b^2

namespace Bracket
variable (p : Quintic) (z : ℂ)

def p1 := 5*z^4 + 3*p.b*z^2 + 2*p.c*z + p.d
def p2 := 20*z^3 + 6*p.b*z + 2*p.c
def p3 := 60*z^2 + 6*p.b
def p4 := 120*z
def q := p.σ*z^2 + p.τ*z + p.υ
def q1 := 2*p.σ*z + p.τ
def q2 := 2*p.σ

theorem dp : HasDerivAt p.eval (p1 p z) z := by
  have t := hasDerivAt_id' z
  have e := (((((t.pow 5).add ((t.pow 3).const_mul p.b)).add
    ((t.pow 2).const_mul p.c)).add (t.const_mul p.d)).add_const p.e)
  convert e using 1
  unfold p1
  norm_num
  ring

theorem dp1 : HasDerivAt (p1 p) (p2 p z) z := by
  have t := hasDerivAt_id' z
  have e := (((((t.pow 4).const_mul 5).add ((t.pow 2).const_mul (3*p.b))).add
    (t.const_mul (2*p.c))).add_const p.d)
  convert e using 1
  unfold p2
  norm_num
  ring

theorem dp2 : HasDerivAt (p2 p) (p3 p z) z := by
  have t := hasDerivAt_id' z
  have e := ((((t.pow 3).const_mul 20).add (t.const_mul (6*p.b))).add_const (2*p.c))
  convert e using 1
  unfold p3
  norm_num
  ring

theorem dp3 : HasDerivAt (p3 p) (p4 z) z := by
  have e := (((hasDerivAt_id' z).pow 2).const_mul 60).add_const (6*p.b)
  convert e using 1
  unfold p4
  norm_num
  ring

theorem dq : HasDerivAt (q p) (q1 p z) z := by
  have t := hasDerivAt_id' z
  have e := (((t.pow 2).const_mul p.σ).add (t.const_mul p.τ)).add_const p.υ
  convert e using 1
  unfold q1
  norm_num
  ring

theorem dq1 : HasDerivAt (q1 p) (q2 p) z := by
  simpa only [q2,mul_one] using ((hasDerivAt_id' z).const_mul (2*p.σ)).add_const p.τ

/-- Schwarzian times the square of the quintic, defined at every x. -/
def kernel := (3/8:ℂ) * ((p1 p z)^2 - (6/5:ℂ)*p2 p z*p.eval z) + q p z*p.eval z

/-- The projective recurrence after clearing powers of P. -/
def jet (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | r+1 => fun x =>
    p.eval x * deriv (jet f r) x - ((r:ℂ)+1/2)*p1 p x*jet f r x -
      ((r:ℂ)*(r+1)/2)*kernel p x*jet f (r-1) x

def a (r : ℕ) := jet p (fun _ => 1) r
def b (r : ℕ) := jet p id r
def c (r : ℕ) (x : ℂ) := b p r x - x * a p r x

def numerator (j : ℕ) (x : ℂ) :=
  ∑ r ∈ Finset.range (j+1), (-1:ℂ)^r * (Nat.choose (j+1) r:ℂ) *
    (Nat.choose (j+1) (j-r):ℂ) * a p r x * b p (j-r) x

#print axioms dp
#print axioms dq
end Bracket
end
end Bolza
