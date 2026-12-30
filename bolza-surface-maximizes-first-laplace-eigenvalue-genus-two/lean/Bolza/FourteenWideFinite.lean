import FourteenWideBase
namespace Bolza.PC.Wide
open Finset IntegerMajorant
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def term (h j p q r : ℕ) :=
  let m := idx j p q r
  if row m = h then
    upper (numR m (p+q+r) * numS h (m/4) * 83^p * 172^q * 41^r)
      (8^(p+q+r) * denS h (m/4) * (p.factorial*q.factorial*r.factorial) *
        1000^p * 1000^q * 1000^r)
  else 0

def subtotal (h j n : ℕ) := sum (fun p => sum (fun q => term h j p q (n-p-q)) (n-p+1)) (n+1)

def total (h j : ℕ) := sum (fun n => subtotal h j (n+1)) 20

theorem quad_bound (h j p q r : ℕ) :
    quad h j p q r ≤ (term h j p q r : ℚ) / scale := by
  unfold quad term
  dsimp only
  split
  · next e =>
    rw [coeff]
    rw [abs_div, abs_mul, rise_abs, shift_abs, e, abs_of_nonneg (by positivity : (0:ℚ) ≤
      (p.factorial:ℚ)*q.factorial*r.factorial), div_mul_div_comm, div_div,
      div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    apply le_trans _ (upper_bound _ _)
    push_cast
    exact le_rfl
  · simp

theorem part_bound (h j : ℕ) : part h j ≤ (total h j : ℚ) / scale := by
  unfold part total maj layer subtotal
  simp only [sum_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun p _ =>
    Finset.sum_le_sum (fun q _ => quad_bound h j p q _)))

theorem cap00 : total 0 0 ≤ 4120000000000000 := by decide +kernel
theorem cap01 : total 0 1 ≤ 16420000000000000 := by decide +kernel
theorem cap10 : total 1 0 ≤ 22320000000000000 := by decide +kernel
theorem cap11 : total 1 1 ≤ 1320000000000000 := by decide +kernel
theorem cap20 : total 2 0 ≤ 12720000000000000 := by decide +kernel
theorem cap21 : total 2 1 ≤ 22120000000000000 := by decide +kernel
theorem cap30 : total 3 0 ≤ 81920000000000000 := by decide +kernel
theorem cap31 : total 3 1 ≤ 37620000000000000 := by decide +kernel

theorem cap_bound (h j : ℕ) (hh : h < 4) (hj : j < 2) :
    ∃ b : ℕ, total h j ≤ b ∧ (b:ℚ) / scale + 8 / (10^5:ℚ) ≤ eps h j := by
  have k : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  have l : j = 0 ∨ j = 1 := by omega
  rcases k with rfl|rfl|rfl|rfl <;> rcases l with rfl|rfl
  · exact ⟨_,cap00,by norm_num [scale,eps]⟩
  · exact ⟨_,cap01,by norm_num [scale,eps]⟩
  · exact ⟨_,cap10,by norm_num [scale,eps]⟩
  · exact ⟨_,cap11,by norm_num [scale,eps]⟩
  · exact ⟨_,cap20,by norm_num [scale,eps]⟩
  · exact ⟨_,cap21,by norm_num [scale,eps]⟩
  · exact ⟨_,cap30,by norm_num [scale,eps]⟩
  · exact ⟨_,cap31,by norm_num [scale,eps]⟩



theorem part_cap (h j : ℕ) (hh : h < 4) (hj : j < 2) :
    part h j + 8 / (10^5:ℚ) ≤ eps h j := by
  obtain ⟨b, hb, hu⟩ := cap_bound h j hh hj
  apply le_trans _ hu
  refine add_le_add ?_ le_rfl
  apply le_trans (part_bound h j)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg scale)

#print axioms part_cap
end Bolza.PC.Wide
