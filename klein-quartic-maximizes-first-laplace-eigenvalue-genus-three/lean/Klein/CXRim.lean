import CXMetric

/-! # Homogeneous edge coordinates are parametrized by arclength
Normalize the Lorentz pairing of two points on a single edge.
The common normalization factors cancel, leaving cosh(s−t).
-/
namespace Klein.Hexagonal
open Real UnitVector Set Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000

theorem onEdge_eval (i j : Fin 6) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (f : Fin 6 → ℝ) :
    ∑ k, (onEdge i j t).val k * f k = (1-t)*f i + t*f j := by
  simp [onEdge,min_eq_right ht.2,max_eq_right ht.1,add_mul,sum_add_distrib,Pi.single_apply]

def arcPoint (i : Fin 6) (a t : ℝ) : Hull :=
  onEdge i (i+1) (sinh t / (sinh (a-t) + sinh t))

variable {a s t : ℝ}
theorem denominator (ha : 0 < a) (ht : t ∈ Icc 0 a) : 0 < sinh (a-t) + sinh t := by
  rcases ht.1.eq_or_lt with h|h
  · rw [←h,sub_zero,sinh_zero,add_zero]
    exact sinh_pos_iff.mpr ha
  exact add_pos_of_nonneg_of_pos (sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)) (sinh_pos_iff.mpr h)

theorem arc_eval (i : Fin 6) (ha : 0 < a) (ht : t ∈ Icc 0 a) (f : Fin 6 → ℝ) :
    ∑ k, (arcPoint i a t).val k * f k =
    (sinh (a-t) * f i + sinh t * f (i+1)) / (sinh (a-t) + sinh t) := by
  have h := denominator ha ht
  have q : sinh t / (sinh (a-t)+sinh t) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sinh_nonneg_iff.mpr ht.1) h.le,
      (div_le_one h).mpr (le_add_of_nonneg_left (sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)))⟩
  rw [arcPoint,onEdge_eval _ _ q]
  field_simp

theorem pair_swap (p q : UnitVector) : pair p q = pair q p := by
  unfold pair
  ring

def arcMass (a t : ℝ) := sinh a / (sinh (a-t)+sinh t)

variable {v : Corners} {i : Fin 6} (ha : 0 < a) (h : pair (v i) (v (i+1)) = cosh a)
include ha h
theorem arc_gram (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) :
    gram v (arcPoint i a s) (arcPoint i a t) =
      arcMass a s * arcMass a t * cosh (s-t) := by
  have u := denominator ha hs
  have w := denominator ha ht
  rw [gram,arc_eval i ha hs,arc_eval i ha ht,arc_eval i ha ht,UnitVector.self,
    UnitVector.self,h,pair_swap (v (i+1)) (v i),h,arcMass,arcMass]
  field_simp
  rw [mul_comm (sinh (a-t) + sinh t)]
  congr 1
  simp only [sinh_sub,cosh_sub]
  linear_combination -(sinh s * sinh t) * cosh_sq_sub_sinh_sq a

theorem arc_norm (ht : t ∈ Icc 0 a) :
    √(gram v (arcPoint i a t) (arcPoint i a t)) = arcMass a t := by
  rw [arc_gram ha h ht ht,sub_self,cosh_zero,mul_one,←sq,sqrt_sq]
  exact (div_pos (sinh_pos_iff.mpr ha) (denominator ha ht)).le

theorem arc_cost (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) :
    chordCost v (arcPoint i a s) (arcPoint i a t) = |s-t| := by
  have p : 0 < arcMass a s := div_pos (sinh_pos_iff.mpr ha) (denominator ha hs)
  have q : 0 < arcMass a t := div_pos (sinh_pos_iff.mpr ha) (denominator ha ht)
  rw [chordCost,arc_norm ha h hs,arc_norm ha h ht,arc_gram ha h hs ht,
    mul_div_cancel_left₀ _ (mul_pos p q).ne',max_eq_right (one_le_cosh _),
    ←cosh_abs (s-t),inverse_cosh (abs_nonneg _)]

omit ha h in
theorem rim_cost (p : Marking) (u : Fin 4) (j : Fin 3)
    (hs : s ∈ Icc 0 (width p (edgeAt u j))) (ht : t ∈ Icc 0 (width p (edgeAt u j))) :
    chordCost (corners (width p) u) (rim j (width p (edgeAt u j)) s)
      (rim j (width p (edgeAt u j)) t) = |s-t| := by
  apply arc_cost (i:=2 * (j.val : Fin 6)) (width_pos p (edgeAt u j)) _ hs ht
  rw [corners,edge_pair (width_pos p _) (width_pos p _) (width_pos p _)]
  fin_cases j <;> rfl

#print axioms rim_cost
end
end Klein.Hexagonal
