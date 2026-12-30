import KAnalyticTail
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp

/-! The boundary matrix uses uniform averages on each centered edge.
The real integral is computed exactly for the retained polynomial.
After transport the omitted tail is small in Frobenius norm. -/
namespace Klein.Column
open MeasureTheory Finset Metric
set_option maxHeartbeats 2500000
noncomputable section

def edgeWeight (k : ℕ) : ℂ := if k % 2 = 0 then 1 / ((k:ℂ)+1) else 0

def quadrature (F : ℂ → ℂ) := ∑ k ∈ range 120, diskCoeff F k * edgeWeight k

def edgeMean (F : ℂ → ℂ) := (∫ y in (-1:ℝ)..1, F (y:ℂ)) / 2

private theorem mono (k : ℕ) : (∫ y in (-1:ℝ)..1, (y:ℂ)^k) / 2 = edgeWeight k := by
  have a : (∫ y in (-1:ℝ)..1, (y:ℂ)^k) =
      (((1:ℝ)^(k+1) - (-1:ℝ)^(k+1)) / (k+1) : ℝ) := by
    rw [← integral_pow,← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_pow]
  rw [a]
  unfold edgeWeight
  split
  · rename_i h
    have b : (-1:ℝ)^k = 1 := (Nat.even_iff.mpr h).neg_one_pow
    rw [pow_succ (-1:ℝ),b,one_pow]
    push_cast
    ring
  · rename_i h
    have b : (-1:ℝ)^k = -1 := (Nat.odd_iff.mpr (show k%2=1 by omega)).neg_one_pow
    rw [pow_succ (-1:ℝ),b,one_pow]
    norm_num

private theorem int_trunc (F : ℂ → ℂ) :
    (∫ y in (-1:ℝ)..1, trunc F y) / 2 = quadrature F := by
  unfold quadrature trunc
  rw [intervalIntegral.integral_finset_sum,Finset.sum_div]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,mul_div_assoc,mono]
  · intro i _
    exact (show Continuous (fun y : ℝ => diskCoeff F i * (y:ℂ)^i) by
      fun_prop).intervalIntegrable _ _

theorem EdgeAnalytic.error {F : ℂ → ℂ} (h : EdgeAnalytic F (10^21)) :
    ‖edgeMean F - quadrature F‖ ≤ 1 / 10^36 := by
  have a : ContinuousOn (fun y : ℝ => F y) (Set.Icc (-1:ℝ) 1) := by
    apply h.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
    intro y hy
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hy).trans (by norm_num)
  have b : Continuous (trunc F) := by
    unfold trunc
    fun_prop
  have x : IntervalIntegrable (fun y : ℝ => F y) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact a
  unfold edgeMean
  rw [← int_trunc,← sub_div,← intervalIntegral.integral_sub x (b.intervalIntegrable _ _),norm_div]
  have z : ‖∫ y in (-1:ℝ)..1, F y - trunc F y‖ ≤ (10^21 * (1/3)^120 * (1 - 1/3)⁻¹) * |1-(-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
    exact h.tail (abs_le.mpr ⟨hy.1.le,hy.2⟩)
  apply (div_le_div_of_nonneg_right z (norm_nonneg _)).trans
  norm_num

def classFactor (plus : Bool) : ℂ :=
  (if plus then 1 else -1) / (7 * (Real.sqrt 2 : ℂ))

def classSum (plus : Bool) (v : ℕ → ℕ → ℂ) : ℂ :=
  ∑ b ∈ range 36, (v b 0 + classFactor plus * ∑ g ∈ range 42, v b (g+1))

private theorem classFactor_norm (plus : Bool) : ‖classFactor plus‖ ≤ 1/7 := by
  have z : (1:ℝ) ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  unfold classFactor
  split <;> simp only [norm_div,norm_mul,norm_neg,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_ofNat] <;>
    apply one_div_le_one_div_of_le (by norm_num) <;> linarith

private theorem transport_error {u v : ℕ → ℕ → ℂ} (plus : Bool)
    (e : ∀ b < 36, ∀ g < 43, ‖u b g - v b g‖ ≤ 1/10^36) :
    ‖classSum plus u - classSum plus v‖ ≤ 1 / 10^33 := by
  unfold classSum
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have step (b : ℕ) (h : b ∈ range 36) :
      ‖u b 0 + classFactor plus * ∑ g ∈ range 42, u b (g+1) -
        (v b 0 + classFactor plus * ∑ g ∈ range 42, v b (g+1))‖ ≤ 7/10^36 := by
    have edge := e b (mem_range.mp h)
    rw [add_sub_add_comm,← mul_sub,← sum_sub_distrib]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (edge 0 (by decide)) (mul_le_mul (classFactor_norm plus)
      ((norm_sum_le _ _).trans (sum_le_sum fun g hg =>
        edge (g+1) (by have := mem_range.mp hg; omega))) (norm_nonneg _) (by norm_num))).trans
    norm_num
  apply (sum_le_sum step).trans
  norm_num

abbrev CMat := ℕ → ℕ → ℂ
def frob (A : CMat) := Real.sqrt (∑ i ∈ range 8, ∑ j ∈ range 8, ‖A i j‖^2)

theorem frob_sq (A : CMat) : frob A ^ 2 = ∑ i ∈ range 8, ∑ j ∈ range 8, ‖A i j‖^2 :=
  Real.sq_sqrt (by positivity)

private theorem frob_error {A B : CMat}
    (h : ∀ i < 8, ∀ j < 8, ‖B i j - A i j‖ ≤ 1 / 10^33) :
    frob A ≤ frob B + 1 / 10^30 := by
  have n : 0 ≤ frob B := Real.sqrt_nonneg _
  have p : 0 ≤ frob B + 1/10^30 := by positivity
  apply (Real.sqrt_le_left p).mpr
  have entry (i : ℕ) (hi : i ∈ range 8) (j : ℕ) (hj : j ∈ range 8) :
      ‖A i j‖^2 ≤ ‖B i j‖^2 + (2 * frob B + 1/10^33) * (1/10^33) := by
    have en : ‖B i j‖ ≤ frob B := by
      unfold frob
      apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      exact (single_le_sum (f:=fun l => ‖B i l‖^2) (fun _ _ => sq_nonneg _) hj).trans
        (single_le_sum (f:=fun k => ∑ l ∈ range 8, ‖B k l‖^2)
          (fun _ _ => by positivity) hi)
    have q := h i (mem_range.mp hi) j (mem_range.mp hj)
    rw [norm_sub_rev] at q
    have r : ‖A i j‖ ≤ ‖B i j‖ + 1/10^33 := by
      linarith only [q,norm_sub_norm_le (A i j) (B i j)]
    linarith only [en,pow_le_pow_left₀ (norm_nonneg _) r 2]
  apply (sum_le_sum fun i hi => sum_le_sum (entry i hi)).trans
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← frob_sq]
  norm_num
  linarith only [n]

/-- The zero transport is the original summand. Indices one through
forty-two correspond to the conjugacy class in the test operator. -/
structure ClassModel (matrix : Bool → CMat) where
  entry : ℕ → ℕ → ℕ → ℕ → ℂ → ℂ
  analytic : ∀ i < 8, ∀ j < 8, ∀ b < 36, ∀ g < 43, EdgeAnalytic (entry i j b g) (10^21)
  coeff : ∀ p i, i < 8 → ∀ j < 8,
    matrix p i j = classSum p (fun b g => quadrature (entry i j b g))

namespace ClassModel
variable {matrix : Bool → CMat} (p : ClassModel matrix)
def exactMatrix (plus : Bool) : CMat := fun i j =>
  classSum plus (fun b g => edgeMean (p.entry i j b g))

theorem quad (plus : Bool) : frob (matrix plus) ≤ frob (p.exactMatrix plus) + 1/10^30 := by
  apply frob_error
  intro i hi j hj
  rw [p.coeff plus i hi j hj]
  exact transport_error plus (fun b hb g hg => (p.analytic i hi j hj b hb g hg).error)
end ClassModel
#print axioms ClassModel.quad
end
end Klein.Column
