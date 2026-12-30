import GSPolynomials
import ClusterScalar
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Scalar and traceless moments

The two channels use the same twenty polynomials and the same nonnegative
holomorphic moments. The split of the traceless series is a conclusion. -/
namespace Klein.Moments
open Scalar Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def scalarValue (H : ℕ → ℝ) (i : ℕ) : ℝ := (1+(-1:ℝ)^i/3)*H i - F i 0
def traceValue (H : ℕ → ℝ) (i : ℕ) : ℝ := (-1:ℝ)^i * H i

def average (p : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [],_ => 0
  | a::l,i => 3*(a:ℝ)*p i + average p l (i+1)

theorem weighted {lam p h : ℕ → ℝ}
    (a : ∀ i < 20, HasSum (fun n => F i (lam n) * p n) (h i))
    (l : List ℤ) (i : ℕ) (bound : i+l.length ≤ 20) :
    HasSum (fun n => expand l i (lam n) * p n) (average h l i) := by
  induction l generalizing i with
  | nil => simp only [expand,average,zero_mul]; exact hasSum_zero
  | cons b l ih =>
    rw [List.length_cons] at bound
    simp only [expand,average]
    exact (((a i (by omega)).mul_left (3*(b:ℝ))).add (ih (i+1) (by omega))).congr_fun
      fun n => by ring

theorem combined (H : ℕ → ℝ) (q t : List ℤ) (len : q.length = t.length)
    (i : ℕ) (ε : ℤ) (sgn : (ε:ℝ) = (-1:ℝ)^i) :
    expand q i 0 + average (scalarValue H) q i + average (traceValue H) t i +
      hol (channel q t ε) (fun j => H (j+i)) = 0 := by
  induction q generalizing t i ε with
  | nil =>
    have e : t = [] := List.length_eq_zero_iff.mp len.symm
    simp only [e,expand,average,channel,hol,add_zero]
  | cons a q ih =>
    cases t with
    | nil => simp at len
    | cons b t =>
      have rest := ih t (by simpa using len) (i+1) (-ε) (by rw [Int.cast_neg,sgn,pow_succ];ring)
      rw [expand,average,average,channel,hol]
      simp only [Nat.zero_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_add,Int.cast_ofNat,
        sgn,scalarValue,traceValue]
      rw [show (fun j : ℕ => H (j+1+i)) = fun j => H (j+(i+1)) by
            funext j;congr 1;omega]
      linear_combination rest

def full (lam p : ℕ → ℝ) (f : ℝ → ℝ) := ∑' i, f (lam i)*p i

def low (lam p : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) := ∑ i ∈ range N, f (lam i)*p i

def high (lam p : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) :=
  ∑' i, f (lam (i+N))*p (i+N)

structure Channels (lam Q T H : ℕ → ℝ) : Prop where
  q : ∀ i < 20, HasSum (fun n => F i (lam n) * Q n) (scalarValue H i)
  t : ∀ i < 20, HasSum (fun n => F i (lam n) * T n) (traceValue H i)
  nonneg : ∀ i, 0 ≤ H i

namespace Channels
variable {lam Q T H : ℕ → ℝ} (a : Channels lam Q T H)
include a

theorem scalar_eq (p : List ℤ) (m : ℤ) (l : List ℤ)
    (e : poly p m = expand l 0) (n : l.length = 20) :
    full lam Q (poly p m) = average (scalarValue H) l 0 := by
  rw [e]
  exact (weighted a.q l 0 (by omega)).tsum_eq

theorem trace_eq (p : List ℤ) (m : ℤ) (l : List ℤ)
    (e : poly p m = expand l 0) (n : l.length = 20) (N : ℕ) :
    low lam T N (poly p m) + high lam T N (poly p m) = average (traceValue H) l 0 := by
  rw [e]
  have h := weighted a.t l 0 (by omega)
  exact (h.summable.sum_add_tsum_nat_add N).trans h.tsum_eq

theorem identity (N : ℕ) (w : Weights) (q t : List ℤ)
    (e : poly q w.qm = expand w.q 0) (g : poly t w.tm = expand w.t 0)
    (n : w.q.length = 20) (k : w.t.length = 20)
    (init : poly q w.qm 0 = (w.constant:ℝ))
    (parts : w.coeffs = w.c0 :: w.c1 :: w.rest) :
    Identity (H 0) (H 1) (fun i => H (i+2)) (full lam Q)
      (low lam T N) (high lam T N) w q t := by
  have v := combined H w.q w.t (n.trans k.symm) 0 1 (by norm_num)
  rw [e] at init
  rw [init,show channel w.q w.t 1 = w.coeffs from rfl,parts,hol,hol] at v
  simp only [Nat.add_zero,Nat.zero_add,Nat.add_assoc] at v
  unfold Identity
  rw [a.scalar_eq q w.qm w.q e n,add_assoc _ (low _ _ _ _) (high _ _ _ _),
    a.trace_eq t w.tm w.t g k N]
  change _ + _ + _ + _ + _ + hol _ (fun i => H (i+2)) = 0
  linarith only [v]

end Channels
end
end Klein.Moments
