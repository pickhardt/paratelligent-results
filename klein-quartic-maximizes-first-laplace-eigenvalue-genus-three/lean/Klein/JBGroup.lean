import JBPolynomial
/-! # The 137 signed frequencies

The seven-fold symmetry kills all products except separations 7d.
The real inner product lets one retain the upper triangle with weights
one and two. This proof includes the zero and final rows. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open KDensity
def diag (f : ℕ → ℕ → ℝ) (d : ℕ) :=
  (copies d : ℝ) * (∑ i ∈ range (count d), f i (i+7*d))

theorem group (f : ℕ → ℕ → ℝ)
    (symm : ∀ i j, f i j = f j i)
    (ortho : ∀ i ∈ range 137, ∀ j ∈ range 137, i ≤ j → (j-i)%7 ≠ 0 → f i j = 0) :
    (∑ i ∈ range 137, ∑ j ∈ range 137, f i j) =
      ∑ d ∈ range 20, diag f d := by
  let g (i j : ℕ) := if i < j then 2*f i j else if i = j then f i j else 0
  have pair (i j : ℕ) : 2*f i j = g i j + g j i := by
    unfold g
    rcases lt_trichotomy i j with p|p|p
    · simp [p,not_lt_of_ge p.le,ne_of_gt p]
    · subst i; simp [two_mul]
    · rw [symm i j]; simp [p,not_lt_of_ge p.le,ne_of_gt p]
  have upper : (∑ i ∈ range 137, ∑ j ∈ range 137, f i j) =
      ∑ i ∈ range 137, ∑ j ∈ range 137, g i j := by
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    simp_rw [mul_sum,pair,sum_add_distrib]
    rw [sum_comm (f:=fun i j => g j i)]
    simp_rw [← mul_sum]
    ring
  let term (i j d : ℕ) := if j = i+7*d then (copies d:ℝ)*f i j else 0
  have bysep (i : ℕ) (hi : i ∈ range 137) (j : ℕ) (hj : j ∈ range 137) :
      g i j = ∑ d ∈ range 20, term i j d := by
    have ki := mem_range.mp hi
    have kj := mem_range.mp hj
    by_cases h : i ≤ j ∧ (j-i)%7 = 0
    · let d := (j-i)/7
      have hd : d < 20 := by unfold d; omega
      have v : j = i + 7*d := by unfold d; omega
      rw [sum_eq_single_of_mem d (mem_range.mpr hd) (by
        intro z _ ne; unfold term;rw [if_neg (by omega)])]
      unfold term g copies
      rw [if_pos v]
      by_cases z : d = 0
      · have p : i = j := by omega
        simp [p,z]
      · simp [show i < j by omega,z]
    · rw [sum_eq_zero (by intro d _; unfold term;rw [if_neg (by omega)])]
      unfold g
      by_cases p : i < j
      · simp [p,ortho i hi j hj p.le (by omega)]
      · simp [p,show i ≠ j by omega]
  have row (i : ℕ) (hi : i ∈ range 137) :
      (∑ j ∈ range 137, g i j) = ∑ d ∈ range 20,
      if i < count d then (copies d:ℝ)*f i (i+7*d) else 0 := by
    rw [sum_congr rfl (bysep i hi),sum_comm]
    apply sum_congr rfl
    intro d _
    unfold count
    split
    · rw [sum_eq_single_of_mem (i+7*d) (mem_range.mpr (by omega))
        (by intro j _ ne; exact if_neg ne)]
      simp [term]
    · apply sum_eq_zero
      intro j hj
      exact if_neg (by have := mem_range.mp hj; omega)
  rw [upper,sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter]
  have p : (range 137).filter (fun i => i < count d) = range (count d) := by
    ext i; simp only [mem_filter,mem_range,count];omega
  rw [p,diag,mul_sum]

#print axioms group
end Tiles
end
end Klein.Stability
