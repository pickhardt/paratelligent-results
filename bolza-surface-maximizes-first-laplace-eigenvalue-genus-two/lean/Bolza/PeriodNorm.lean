import PeriodNormTail

/-! A rational enclosure of the common period norm. The accumulator
stores the central binomial square and the partial sum through index n.
Its input consists entirely of the powers in the norm series. -/

namespace Bolza.PeriodNorm
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private def row : ℕ → ℚ × ℚ
  | 0 => (1, 4/3)
  | n+1 =>
    let r := row n
    let a := r.1 * ((2*(n:ℚ)+1)/(2*n+2))^2
    (a, r.2 + a * (1/(8*((n:ℚ)+1)+1) + 1/(8*((n:ℚ)+1)+3)))

private theorem row_spec (n : ℕ) :
    ((row n).1 : ℝ) = v n ∧ ((row n).2 : ℝ) = partialSum n := by
  induction n with
  | zero => norm_num [row,partialSum,term,v,weight]
  | succ n ih =>
    have ps : partialSum (n+1) = partialSum n + term (n+1) := sum_range_succ _ _
    rw [ps,term,v_succ]
    unfold ratio weight
    simp only [row]
    push_cast
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private theorem finite :
    (14281252/10000000:ℚ) < (row 64).2 + (row 64).1 * (64/(4*64+2)) ∧
    (row 64).2 + (row 64).1 * ((2*64+1)/(8*64+8)) < (14281254/10000000:ℚ) := by
  decide +kernel

theorem bounds : (1.4281252:ℝ) < S ∧ S < 1.4281254 := by
  have a := Rat.cast_lt (K := ℝ) |>.mpr finite.1
  have b := Rat.cast_lt (K := ℝ) |>.mpr finite.2
  push_cast at a b
  rw [(row_spec 64).1,(row_spec 64).2] at a b
  obtain ⟨l,u⟩ := enclose 64
  refine ⟨lt_of_lt_of_le ?_ l,lt_of_le_of_lt u ?_⟩
  · norm_num [lower,low] at a ⊢
    exact a
  · norm_num [upper,high] at b ⊢
    exact b

#print axioms bounds
end Bolza.PeriodNorm
