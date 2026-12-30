import JBGroup
/-! # Reindex the product of the radial polynomials

The derivative case may have power −1 at the constant monomial.
Its coefficient is zero. After removing that case, the powers
add as natural numbers including at the center. -/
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

def exponent (e : ℤ) (i a : ℕ) := mdeg i + 2*a - if e=0 then 0 else 1
def R (e : ℤ) (i : ℕ) (r : ℝ) :=
  ∑ a ∈ range 52, localCoeff e i a * r^exponent e i a

theorem goodPow (e : ℤ) (i a : ℕ) (h : localCoeff e i a ≠ 0) :
    (if e=0 then 0 else 1) ≤ mdeg i + 2*a := by
  split
  · omega
  · rename_i he
    by_contra! v
    have ha : a = 0 := by omega
    have hz : mdeg i = 0 := by omega
    have hi : freqZ i = 0 := Int.natAbs_eq_zero.mp hz
    exact h (by simp [localCoeff,ha,mult,hz,hi,he])

theorem powAdd (e : ℤ) (d i a b : ℕ) (h : localCoeff e i a ≠ 0)
    (k : localCoeff e (i+7*d) b ≠ 0) :
    exponent e i a + exponent e (i+7*d) b =
      degree e d (shift i (i+7*d)+a+b) := by
  have u := goodPow _ _ _ h
  have v := goodPow _ _ _ k
  unfold exponent degree shift
  unfold mdeg freqZ at *
  by_cases p : e=0
  · simp only [p,if_true] at *
    omega
  · simp only [p,if_false] at *
    omega

theorem bounds (i : ℕ) (hi : i < 137) : mdeg i ≤ 68 := by
  unfold mdeg freqZ; omega

theorem multiply (e : ℤ) (d i : ℕ) (hi : i ∈ range (count d)) (r : ℝ) :
    R e i r * R e (i+7*d) r =
      ∑ p ∈ range 171, coeffPair e d p i * r^degree e d p := by
  let j := i+7*d
  let s := shift i j
  have t : i < 137-7*d := mem_range.mp hi
  have bs : s ≤ 68 := by
    unfold s shift
    have p := bounds i (by omega)
    have q := bounds j (by unfold j; omega)
    omega
  let T (a b : ℕ) := localCoeff e i a * localCoeff e j b * r^degree e d (s+a+b)
  have start : R e i r * R e j r = ∑ a ∈ range 52, ∑ b ∈ range 52, T a b := by
    unfold R
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    unfold T
    by_cases h : localCoeff e i a = 0
    · simp [h]
    by_cases k : localCoeff e j b = 0
    · simp [k]
    rw [mul_mul_mul_comm,← pow_add,powAdd e d i a b h k]
  let U (p a b : ℕ) := if p=s+a+b then T a b else (0:ℝ)
  have isolate (a : ℕ) (ha : a ∈ range 52) (b : ℕ) (hb : b ∈ range 52) :
      T a b = ∑ p ∈ range 171, U p a b := by
    have qa := mem_range.mp ha
    have qb := mem_range.mp hb
    rw [sum_eq_single_of_mem (s+a+b) (mem_range.mpr (by omega)) (by
      intro p _ ne; exact if_neg ne)]
    simp [U]
  have atp (p : ℕ) (_ : p ∈ range 171) :
      (∑ a ∈ range 52, ∑ b ∈ range 52, U p a b) = coeffPair e d p i * r^degree e d p := by
    change _ = (if s ≤ p ∧ p-s ≤ 102 then convolution e i j (p-s) else 0) * _
    split
    · unfold convolution
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      split
      · rw [sum_eq_single_of_mem (p-s-a) (mem_range.mpr (by omega)) (by
          intro b _ ne; unfold U;rw [if_neg (by omega)])]
        unfold U T
        rw [if_pos (by omega),show s+a+(p-s-a)=p by omega]
      · rw [zero_mul]
        apply sum_eq_zero
        intro b hb
        have := mem_range.mp hb
        unfold U
        rw [if_neg (by omega)]
    · rw [zero_mul]
      apply sum_eq_zero
      intro a ha
      apply sum_eq_zero
      intro b hb
      have qa := mem_range.mp ha
      have qb := mem_range.mp hb
      unfold U
      rw [if_neg (by omega)]
  change R e i r * R e j r = _
  rw [start,← sum_congr rfl atp,sum_comm (f:=fun p a => ∑ b ∈ range 52, U p a b)]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm (f:=fun p b => U p a b)]
  exact sum_congr rfl (isolate a ha)

#print axioms multiply
end Tiles
end
end Klein.Stability
