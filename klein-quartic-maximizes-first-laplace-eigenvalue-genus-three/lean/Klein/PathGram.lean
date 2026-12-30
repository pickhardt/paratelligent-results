import PathDefs

/-! Control the centered slopes along any displacement in the coordinate
box. Sum the weights into the Gram matrix before taking absolute values,
so signed contributions to the same coefficient can cancel. -/
namespace Klein.Box
open Finset

private theorem gram_expansion (n : ℕ) (p : ℕ → ℝ) (v : ℕ → Point) (d : Point) :
    (∑ j ∈ range n, p j * (dot (v j) d)^2) =
    ∑ k : Fin 12, ∑ l : Fin 12,
      (∑ j ∈ range n, p j * v j k * v j l) * d k * d l := by
  calc
    _ = ∑ j ∈ range n, ∑ k : Fin 12, ∑ l : Fin 12,
        p j * v j k * v j l * d k * d l := by
      apply sum_congr rfl
      intro j _
      unfold dot
      rw [sq, ← mul_assoc, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro l _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_mul, sum_mul]

theorem Shape.bounds {w : Word} {c x : Point} (a : Shape w c) (h : Close x c) :
    (∀ j ∈ range w.n, dot (slope w c j) (x-c) ≤ 0.22) ∧
    (∑ j ∈ range w.n, massAt w c j * (dot (slope w c j) (x-c))^2) ≤
      0.0081 * w.value c := by
  have hd : ∀ k, |(x-c) k| ≤ widths k := h
  constructor
  · intro j hj
    exact (le_abs_self _).trans ((support_bound _ hd).trans (a.upper j hj))
  · rw [gram_expansion]
    apply le_trans _ a.gram
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro l _
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hd k) (abs_nonneg _)) (hd l)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hd k)))

end Klein.Box
