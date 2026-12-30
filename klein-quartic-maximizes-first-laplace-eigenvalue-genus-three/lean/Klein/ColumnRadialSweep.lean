import ColumnRadial

/-! The checker evaluates the polynomial coefficients by two running sums.
The differential-operator proof uses a three-term recurrence. Both yield
the same coefficients over exact scalars at every step. -/
namespace Klein.Column
open Finset
noncomputable section
set_option maxHeartbeats 1500000

variable (m : ℕ)
def moment (n : ℕ) := (k m n:ℝ) * coeff m n
def prefixSum (n : ℕ) := ∑ i ∈ range n, coeff m i
def triangleSum (n : ℕ) := ∑ j ∈ range n, prefixSum m (j+1)

theorem first_difference (n : ℕ) :
    moment m (n+1) - moment m n = -ell * prefixSum m (n+1) := by
  induction n with
  | zero =>
    unfold moment prefixSum
    rw [recurrence]
    simp [k]
  | succ n ih =>
    unfold moment prefixSum at ih ⊢
    have h := recurrence m (n+1)
    rw [Nat.succ_sub_one] at h
    rw [sum_range_succ]
    linarith only [h,ih]

theorem moment_sum (n : ℕ) : moment m n = -ell * triangleSum m n := by
  induction n with
  | zero => simp [moment,k,triangleSum]
  | succ n ih =>
    unfold triangleSum at ih ⊢
    rw [sum_range_succ]
    linarith only [first_difference m n,ih]

theorem weighted_sum (n : ℕ) :
    triangleSum m n = ∑ i ∈ range n, ((n:ℝ)-i) * coeff m i := by
  induction n with
  | zero => simp [triangleSum]
  | succ n ih =>
    unfold triangleSum prefixSum at ih ⊢
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ,← add_assoc,← sum_add_distrib]
    push_cast
    congr 1
    · apply sum_congr rfl
      intro i _
      ring
    · ring

structure Running where
  a : ℝ
  b : ℝ
  c : ℝ

def sweep : ℕ → Running
  | 0 => ⟨0,0,1⟩
  | n+1 =>
    let p := sweep n
    let a := p.a + p.c
    let b := p.b + a
    ⟨a,b,-ell*b/(k m (n+1):ℝ)⟩

theorem sweep_eq (n : ℕ) :
    sweep m n = ⟨prefixSum m n,triangleSum m n,coeff m n⟩ := by
  induction n with
  | zero => simp [sweep,prefixSum,triangleSum,initial]
  | succ n ih =>
    have v : 0 < (k m (n+1):ℝ) := by unfold k; push_cast; positivity
    have a : prefixSum m (n+1) = prefixSum m n + coeff m n := sum_range_succ _ _
    have b : triangleSum m (n+1) = triangleSum m n + prefixSum m (n+1) :=
      sum_range_succ _ _
    have c : -ell * triangleSum m (n+1)/(k m (n+1):ℝ) = coeff m (n+1) := by
      rw [div_eq_iff v.ne',← moment_sum,moment,mul_comm]
    simp only [sweep,ih,← a,← b,c]

#print axioms sweep_eq
end
end Klein.Column
