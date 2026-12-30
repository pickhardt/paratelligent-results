import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact rational coefficients of the transported Bolza forms.
The exponent m can be negative. We use Euclidean division by four. -/
namespace Bolza.PC
open Finset

def rise (a : ℚ) (n : ℕ) : ℚ := ∏ k ∈ range n, (a + k)
def shift (h : ℕ) (t : ℤ) : ℚ :=
  (∏ k ∈ range t.toNat, ((2*(h:ℚ)+1+8*k)/(2*(h:ℚ)+5+8*k))) *
  (∏ k ∈ range (-t).toNat, ((2*(h:ℚ)-3-8*k)/(2*(h:ℚ)-7-8*k)))
def idx (j p q r : ℕ) : ℤ := (j:ℤ) + 2*p + q - r
def row (m : ℤ) : ℕ := (m%4).toNat
def coeff (j p q r : ℕ) : ℚ :=
  let m := idx j p q r
  rise ((3-2*(m:ℚ))/8) (p+q+r) * shift (row m) (m/4) /
    ((p.factorial:ℚ)*q.factorial*r.factorial)

/-- Sum over all triples with total degree n. -/
def layer {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → ℕ → R) (n : ℕ) : R :=
  ∑ p ∈ range (n+1), ∑ q ∈ range (n-p+1), f p q (n-p-q)

def quad (h j p q r : ℕ) : ℚ :=
  if row (idx j p q r) = h then
    |coeff j p q r| * (45/1000)^p * (64/1000)^q * (135/10000)^r
  else 0

def maj (h j n : ℕ) : ℚ := layer (quad h j) n

def part (h j : ℕ) : ℚ := ∑ n ∈ range 20, maj h j (n+1)

def eps (h j : ℕ) : ℚ :=
  if h = 0 then (if j = 0 then 505029 else 5208717) / 1000000000
  else if h = 1 then (if j = 0 then 8098254 else 175446) / 1000000000
  else if h = 2 then (if j = 0 then 5908722 else 8077661) / 1000000000
  else (if j = 0 then 26058323 else 17652797) / 1000000000
end Bolza.PC
