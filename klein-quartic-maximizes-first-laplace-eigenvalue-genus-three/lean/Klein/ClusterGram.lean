import Mathlib.Algebra.BigOperators.Ring.Finset
import Cluster
import Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! A finite proof of the eight-dimensional variational step. The rows
are expressed in an eigenbasis for the compression of the test form.
No independence hypothesis or pre-existing eighth mode below the
cutoff is needed. -/
namespace Klein
open Finset
noncomputable section
set_option maxHeartbeats 3000000

structure SpectralRows where
  N : ℕ
  u : ℕ → ℕ → ℝ
  orthogonal : ∀ j ∈ range 8, ∀ k ∈ range 8, k ≠ j →
    (∑ i ∈ range N, u j i * u k i) = 0

namespace SpectralRows
variable (a : SpectralRows)
def mass (j : ℕ) : ℝ := ∑ i ∈ range a.N, (a.u j i)^2
def mix (c : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range 8, c j * a.u j i
def leverage (i : ℕ) : ℝ := ∑ j ∈ range 8, (a.u j i)^2 / a.mass j

theorem project (c : ℕ → ℝ) (j : ℕ) (hj : j ∈ range 8) :
    (∑ i ∈ range a.N, a.u j i * a.mix c i) = c j*a.mass j := by
  simp only [mix,mul_sum]
  rw [sum_comm,sum_eq_single_of_mem j hj]
  · rw [mass,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · intro k hk ne
    calc
      _ = c k * ∑ i ∈ range a.N, a.u j i * a.u k i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [a.orthogonal j hj k hk ne,mul_zero]

theorem energy (c : ℕ → ℝ) :
    (∑ i ∈ range a.N, a.mix c i ^ 2) = ∑ j ∈ range 8, c j^2 * a.mass j := by
  calc
    _ = ∑ i ∈ range a.N, ∑ j ∈ range 8, c j * a.u j i * a.mix c i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul]; exact sq _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      simp only [mul_assoc,← mul_sum]
      rw [a.project c j hj]; ring

theorem bessel (pos : ∀ j ∈ range 8, 0 < a.mass j) (i : ℕ) (hi : i ∈ range a.N) :
    a.leverage i ≤ 1 := by
  let c : ℕ → ℝ := fun j => a.u j i / a.mass j
  have e : a.mix c i = a.leverage i := by
    exact sum_congr rfl fun j _ => by unfold c; ring
  have eq : (∑ k ∈ range a.N, a.mix c k ^ 2) = a.leverage i := by
    rw [a.energy]
    exact sum_congr rfl fun j hj => by
      have hm := pos j hj
      unfold c; field_simp; ring
  have single : a.mix c i ^ 2 ≤ ∑ k ∈ range a.N, a.mix c k ^ 2 :=
    single_le_sum (f:=fun k => a.mix c k ^ 2) (fun _ _ => sq_nonneg _) hi
  rw [eq,e] at single
  nlinarith only [single,sq_nonneg (a.leverage i-1)]

theorem total (pos : ∀ j ∈ range 8, 0 < a.mass j) :
    (∑ i ∈ range a.N, a.leverage i) = 8 := by
  unfold leverage
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ range 8, (1:ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv]
      exact div_self (pos j hj).ne'
    _ = 8 := by norm_num

theorem fan {lam : ℕ → ℝ} (sorted : Monotone lam)
    (pos : ∀ j ∈ range 8, 0 < a.mass j) :
    excess lam ≤ ∑ i ∈ range a.N, (lam i-G)*a.leverage i := by
  let f : ℕ → ℝ := fun i => if i < 8 then lam i-lam 7 else 0
  have b : ∀ i ∈ range a.N, f i ≤ (lam i-lam 7)*a.leverage i := by
    intro i hi
    dsimp [f]; split
    · rename_i h
      exact le_mul_of_le_one_right (sub_nonpos.mpr (sorted (by omega : i ≤ 7))) (a.bessel pos i hi)
    · rename_i h
      apply mul_nonneg (sub_nonneg.mpr (sorted (by omega : 7 ≤ i)))
      exact sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (pos j hj).le
  have c : (∑ i ∈ range 8, (lam i-lam 7)) ≤ ∑ i ∈ range a.N, f i := by
    have d : (∑ i ∈ range 8, (lam i-lam 7)) = ∑ i ∈ range 8, f i :=
      sum_congr rfl fun i hi => (if_pos (mem_range.mp hi)).symm
    rw [d]
    rcases le_total a.N 8 with h|h
    · rw [← sum_sdiff (range_mono h) (f:=f)]
      apply add_le_of_nonpos_left
      apply sum_nonpos
      intro i hi
      have lt := mem_range.mp (mem_sdiff.mp hi).1
      rw [show f i = lam i-lam 7 from if_pos lt]
      exact sub_nonpos.mpr (sorted (Nat.le_of_lt_succ lt))
    · exact le_of_eq (sum_subset (range_mono h) (fun _ _ hi => if_neg (mt mem_range.mpr hi)))
  have e := c.trans (sum_le_sum b)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,a.total pos,sum_const,card_range,nsmul_eq_mul] at e
  unfold excess
  simp only [sub_mul,sum_sub_distrib,← mul_sum,a.total pos,sum_const,card_range,nsmul_eq_mul]
  norm_num at e ⊢
  linarith only [e]

theorem compare {lam : ℕ → ℝ} {z : ℝ} (sorted : Monotone lam)
    (gap : G ≤ lam 0) (hz : 0 < z) (h : ∀ j ∈ range 8, z ≤ a.mass j) :
    z * excess lam ≤ ∑ j ∈ range 8, ∑ i ∈ range a.N, (lam i-G) * (a.u j i)^2 := by
  have pos : ∀ j ∈ range 8, 0 < a.mass j := fun j hj => hz.trans_le (h j hj)
  apply (mul_le_mul_of_nonneg_left (a.fan sorted pos) hz.le).trans
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [leverage,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hg := sub_nonneg.mpr (gap.trans (sorted (Nat.zero_le i)))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (pos j hj)]
  linarith only [mul_le_mul_of_nonneg_left (h j hj) (mul_nonneg hg (sq_nonneg (a.u j i)))]

end SpectralRows
end
end Klein
