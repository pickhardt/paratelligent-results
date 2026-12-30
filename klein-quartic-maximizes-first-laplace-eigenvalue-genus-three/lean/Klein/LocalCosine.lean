import Frame

/-! Convert the cubic identity from integer entries to its action
on arbitrary real vectors in the image of the cosine matrix. -/
namespace Klein.Darts
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cosineEntry (i j : ℕ) := (M.getD i []).getD j (0 : ℤ)
def pairing (i j n : ℕ) :=
  ((List.range n).map (fun k => coeff i k * cosineEntry k j)).sum

theorem pairingCheck : (List.range 21).all (fun i => (List.range 21).all
    (fun j => pairing i j 21 == -14*cosineEntry i j)) = true := by decide +kernel

theorem realPairing (i j n : ℕ) :
    (∑ k ∈ range n, (coeff i k : ℝ) * (cosineEntry k j : ℝ)) =
      (pairing i j n : ℝ) := by
  unfold pairing
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]
    simp

theorem realCubic (i j : ℕ) (hi : i ∈ range 21) (hj : j ∈ range 21) :
    (∑ k ∈ range 21, (coeff i k : ℝ)*(cosineEntry k j : ℝ)) =
      -14*(cosineEntry i j : ℝ) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pairingCheck i
    (List.mem_range.mpr (mem_range.mp hi))) j (List.mem_range.mpr (mem_range.mp hj))
  simp only [beq_iff_eq] at h
  rw [realPairing,h]
  norm_num

theorem imageEigen (v y : ℕ → ℝ)
    (image : ∀ i ∈ range 21, y i = ∑ j ∈ range 21, (cosineEntry i j : ℝ)*v j)
    (i : ℕ) (hi : i ∈ range 21) :
    (∑ k ∈ range 21, (coeff i k : ℝ)*y k) = -14*y i := by
  calc
    _ = ∑ k ∈ range 21, ∑ j ∈ range 21,
        (coeff i k : ℝ)*(cosineEntry k j : ℝ)*v j := by
      apply sum_congr rfl
      intro k hk
      rw [image k hk,← scaleSum]
      apply sum_congr rfl
      intro j hj
      rw [mul_assoc]
    _ = -14*y i := by
      rw [sum_comm,image i hi,← scaleSum]
      apply sum_congr rfl
      intro j hj
      simp_rw [mul_comm _ (v j)]
      rw [scaleSum,realCubic i j hi hj]
      ring
#print axioms imageEigen
end Klein.Darts
