import ColumnSweepLink
import KAnalyticQuadrature

/-! The imperative edge integration uses sixty terms. The mean on the
symmetric interval annihilates odd monomials, so the sixty steps give
the full degree-119 rule. -/
namespace Klein.Column
open Finset
set_option maxHeartbeats 1600000

private def averageLoop (f : P) (n : ℕ) : Ball := Id.run do
  let mut v : Ball := 0
  for i in [:n] do
    v := v + (polyCoeff f (2*i)).div (2*i)
  return v

private def accumulate (f : P) (n : ℕ) : Ball :=
  (List.range' 0 n).foldl (fun (v : Ball) i =>
    v + (polyCoeff f (2*i)).div (2*i)) 0

private theorem average_unroll (f : P) (n : ℕ) : averageLoop f n = accumulate f n := by
  simp only [averageLoop, Std.Range.forIn_eq_forIn_range', pure_bind,
    List.forIn_pure_yield_eq_foldl, Std.Range.size, Nat.sub_zero, Nat.div_one]
  rfl

private theorem add_term (f : P) (n : ℕ) : accumulate f (n+1) =
    accumulate f n + (polyCoeff f (2*n)).div (2*n) := by
  unfold accumulate
  rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
  rfl

variable {p : ℕ → ℂ} (h : ParamOk p)

private theorem even_mean (f : P) (n : ℕ) :
    exactValue h (accumulate f n) =
    ∑ k ∈ range (2*n), exactValue h (polyCoeff f k) * edgeWeight k := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,sum_range_zero]
    change exactValue h (Ball.lit 0 0) = 0
    rw [lit_coordinate]
    apply Complex.ext <;> simp
  | succ n ih =>
    rw [add_term, exact_add, exact_div, ih, show 2*(n+1)=2*n+1+1 by omega,
      sum_range_succ, sum_range_succ]
    rw [show edgeWeight (2*n+1) = 0 from if_neg (by omega : ¬ (2*n+1)%2 = 0),
      show edgeWeight (2*n) = 1/(((2*n:ℕ):ℂ)+1) from if_pos (by omega : (2*n)%2 = 0)]
    simp only [mul_zero,add_zero,div_eq_mul_inv,one_mul]

theorem integral_eq (f : P) : exactValue h (integral f) =
    ∑ k ∈ range 120, exactValue h (polyCoeff f k) * edgeWeight k := by
  change exactValue h (averageLoop f 60) = _
  rw [average_unroll]
  exact even_mean h f 60

theorem integral_error (f : P) {F : ℂ → ℂ} (ha : EdgeAnalytic F (10^21))
    (coeffs : ∀ k < 120, exactValue h (polyCoeff f k) = diskCoeff F k) :
    ‖edgeMean F - exactValue h (integral f)‖ ≤ 1/10^36 := by
  have e : exactValue h (integral f) = quadrature F := by
    rw [integral_eq,quadrature]
    exact sum_congr rfl fun k hk => by rw [coeffs k (mem_range.mp hk)]
  rw [e]
  exact ha.error

#print axioms integral_eq
#print axioms integral_error
end Klein.Column
