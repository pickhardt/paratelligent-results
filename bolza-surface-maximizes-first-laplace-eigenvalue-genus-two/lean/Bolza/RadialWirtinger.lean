import RadialTile
import Mathlib.Analysis.Complex.Basic

/-! Polar monomials in independent complex variables. Differentiate
first in v and then in u, and only then set (u,v) = (z,conj z).
The proof includes z = 0. -/

namespace Bolza.Radial
noncomputable section
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
variable (l : ℤ) (m : ℕ) (a : ℤ)

def tensor : ℕ → ℂ → ℂ → ℂ
  | 0,u,_ => coeff l m a 0 * u^m
  | n+1,u,v => tensor n u v + coeff l m a (n+1) * u^(m+n+1) * v^(n+1)

def partialV : ℕ → ℂ → ℂ → ℂ
  | 0,_,_ => 0
  | n+1,u,v => partialV n u v + coeff l m a (n+1) * (n+1:ℂ) * v^n * u^(m+n+1)

def mixed : ℕ → ℂ → ℂ → ℂ
  | 0,_,_ => 0
  | n+1,u,v => mixed n u v + (k m (n+1):ℂ) * coeff l m a (n+1) * u^(m+n) * v^n

theorem partialV_hasDeriv (n : ℕ) (u v : ℂ) :
    HasDerivAt (tensor l m a n u) (partialV l m a n u v) v := by
  induction n with
  | zero => exact hasDerivAt_const v _
  | succ n ih =>
    have e : tensor l m a (n+1) u = fun t => tensor l m a n u t +
        coeff l m a (n+1) * u^(m+n+1) * t^(n+1) := by funext t; rw [tensor]
    rw [e]
    convert ih.add ((hasDerivAt_pow (n+1) v).const_mul ((coeff l m a (n+1):ℂ) * u^(m+n+1))) using 1
    rw [partialV,Nat.succ_sub_one]
    push_cast
    ring

theorem mixed_hasDeriv (n : ℕ) (u v : ℂ) :
    HasDerivAt (fun t => partialV l m a n t v) (mixed l m a n u v) u := by
  induction n with
  | zero => exact hasDerivAt_const u 0
  | succ n ih =>
    have e : (fun t => partialV l m a (n+1) t v) = fun t => partialV l m a n t v +
        coeff l m a (n+1) * (n+1:ℂ) * v^n * t^(m+n+1) := by funext t; rw [partialV]
    rw [e]
    convert ih.add ((hasDerivAt_pow (m+n+1) u).const_mul
      ((coeff l m a (n+1):ℂ) * (n+1:ℂ) * v^n)) using 1
    rw [mixed,Nat.succ_sub_one]
    unfold k
    push_cast
    ring

theorem mixed_eq (n : ℕ) (u v : ℂ) :
    deriv (fun t => deriv (tensor l m a n t) v) u = mixed l m a n u v := by
  have h : (fun t => deriv (tensor l m a n t) v) = (fun t => partialV l m a n t v) :=
    funext fun t => (partialV_hasDeriv l m a n t v).deriv
  rw [h]
  exact (mixed_hasDeriv l m a n u v).deriv

theorem restriction (n : ℕ) (z : ℂ) :
    tensor l m a n z (conj z) = z^m * expansion l m a n (‖z‖^2) ∧
    mixed l m a n z (conj z) = z^m * lap l m a n (‖z‖^2) := by
  have h : ((‖z‖^2 : ℝ):ℂ) = z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  induction n with
  | zero => simp [tensor,expansion,lap,mixed,mul_comm]
  | succ n ih =>
    constructor
    · rw [tensor,expansion,ih.1,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,h,
        mul_pow,Nat.add_assoc,pow_add]
      ring
    · rw [mixed,lap,ih.2,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,
        Complex.ofReal_pow,h,mul_pow,pow_add]
      push_cast
      ring

def diskOperator (f : ℂ → ℂ → ℂ) (z : ℂ) :=
  -(1-z*conj z)^2 * deriv (fun u => deriv (f u) (conj z)) z

theorem operator_eq (n : ℕ) (z : ℂ) :
    diskOperator (tensor l m a n) z - eigen l * tensor l m a n z (conj z) =
      z^m * residual l m a n (‖z‖^2) := by
  obtain ⟨a₁,a₂⟩ := restriction l m a n z
  rw [diskOperator,mixed_eq,a₁,a₂,residual,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  ring

def project (r : Option ℕ) (m : ℕ) (w : ℂ) : ℝ :=
  match r with
  | none => w.re
  | some j => if m % 8 = j then w.im else -w.im

theorem angular_operator (r : Option ℕ) (z : ℂ) :
    project r m (diskOperator (tensor l m a 24) z - eigen l * tensor l m a 24 z (conj z)) =
    angular r m z * residual l m a 24 (‖z‖^2) := by
  rw [operator_eq]
  cases r with
  | none => simp [project,angular,Complex.mul_re]
  | some j => simp [project,angular,Complex.mul_im]

/-- Sum of the absolute residuals of all components, expressed using
complex derivatives of the exact polynomial data. -/
def Family.operatorEnvelope (t : Family) (z : ℂ) :=
  (t.entries.map fun w => |(w.2.map fun q =>
     project w.1 q.1 (diskOperator (tensor t.idx q.1 q.2 24) z -
       eigen t.idx * tensor t.idx q.1 q.2 24 z (conj z))).sum|).sum

theorem Family.operatorEnvelope_eq (t : Family) (z : ℂ) :
    t.operatorEnvelope z = envelope t.idx t.entries z := by
  simp only [operatorEnvelope,envelope,channel,angular_operator]

theorem Family.operator_bound (t : Family) (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    t.operatorEnvelope z ≤ 0.0000000001 := by
  rw [operatorEnvelope_eq]
  exact t.tile_bound z hz

#print axioms Family.operator_bound
end
end Bolza.Radial
