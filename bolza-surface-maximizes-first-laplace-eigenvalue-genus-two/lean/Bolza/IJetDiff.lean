import IJetShift

/-! The diagonal of the jet pairing fixes every entry in the last row.
Taking a finite difference moves one derivative to the third factor. -/
namespace Bolza.Crossing.Moment
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

def fac (i : ℕ) : ℝ := (i.factorial : ℝ) * ((i+1).factorial : ℝ)
def diag (M : Table) (i : ℕ) := M i 0 0 i
def diff (f : ℕ → ℝ) (i s : ℕ) :=
  ∑ k ∈ range (s+1), (s.choose k : ℝ) * ((-1:ℝ)^k * f (i-k))

theorem fac_ne (i : ℕ) : fac i ≠ 0 := by
  unfold fac
  positivity

theorem fac_succ (i : ℕ) : fac (i+1) = down (i+1)*fac i := by
  unfold fac down
  rw [Nat.factorial_succ (i+1),Nat.factorial_succ i]
  push_cast
  ring

theorem diff_step (f : ℕ → ℝ) (i s : ℕ) : diff f (i+1) (s+1) =
    diff f (i+1) s - diff f i s := by
  unfold diff
  rw [sum_choose_succ_mul (fun k _ => (-1:ℝ)^k * f (i+1-k)) s,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [pow_succ,Nat.add_sub_add_right]
  ring

theorem diff_long (f : ℕ → ℝ) (i s : ℕ) (hs : s ≤ i) :
    diff f i s = ∑ k ∈ range (i+1), (s.choose k : ℝ) * ((-1:ℝ)^k * f (i-k)) := by
  apply sum_subset (range_mono (Nat.succ_le_succ hs))
  intro k _ h
  simp [Nat.choose_eq_zero_of_lt (show s < k by simp only [mem_range] at h;omega)]

variable {M : Table} (h : Adjoint M)
include h

theorem Adjoint.difference (i s : ℕ) (hs : s ≤ i) :
    M i 0 s (i-s) = (-1:ℝ)^s * fac i * diff (fun m => diag M m / fac m) i s := by
  induction s generalizing i with
  | zero =>
    simp [diff,diag,mul_div_cancel₀ _ (fac_ne i)]
  | succ s ih =>
    cases i with
    | zero => omega
    | succ i =>
      have le := Nat.le_of_succ_le_succ hs
      have e := h.right i s (i-s) (Nat.add_sub_of_le le).symm
      rw [← show i+1-s = i-s+1 by omega,ih (i+1) (by omega),ih i le] at e
      rw [Nat.add_sub_add_right,pow_succ,diff_step,fac_succ]
      rw [fac_succ] at e
      linear_combination e

#print axioms Adjoint.difference
end
end Bolza.Crossing.Moment
