import FourteenWideBase
import PeriodSeries
import PeriodLayer
namespace Bolza.PC.Wide
open Finset
noncomputable section
set_option maxHeartbeats 1500000

structure Parameters where
  b : ℂ
  c : ℂ
  e : ℂ
  hb : ‖b‖ ≤ 0.083
  hc : ‖c‖ ≤ 0.172
  he : ‖e‖ ≤ 0.041

namespace Parameters
variable (a : Parameters)

def mon (p q r : ℕ) := a.b^p * a.c^q * a.e^r
def contribution (h j p q r : ℕ) :=
    if row (idx j p q r) = h then (coeff j p q r : ℂ) * a.mon p q r else 0
def degree (h j : ℕ) : ℕ → ℂ := layer (a.contribution h j)
def C (h j : ℕ) := ∑' n, a.degree h j n

theorem entry_le (h j p q r : ℕ) :
    ‖a.contribution h j p q r‖ ≤ (quad h j p q r : ℝ) := by
  unfold contribution quad
  split
  · simp only [mon,norm_mul,norm_pow,Complex.norm_ratCast,Rat.cast_mul,
      Rat.cast_abs,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
    rw [← mul_assoc,← mul_assoc]
    have b : ‖a.b‖ ≤ (83:ℝ)/1000 := a.hb.trans (by norm_num)
    have c : ‖a.c‖ ≤ (172:ℝ)/1000 := a.hc.trans (by norm_num)
    have e : ‖a.e‖ ≤ (41:ℝ)/1000 := a.he.trans (by norm_num)
    gcongr
  · simp

theorem degree_le (h j n : ℕ) : ‖a.degree h j n‖ ≤ (maj h j n : ℝ) := by
  simp only [degree,maj,layer,Rat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun q _ => a.entry_le _ _ _ _ _)

theorem degree_zero (h j : ℕ) (hj : j < 2) :
    a.degree h j 0 = (if h = j then 1 else 0) := by
  have k : j = 0 ∨ j = 1 := by omega
  rcases k with rfl|rfl <;>
    norm_num [degree,layer,contribution,mon,coeff,row,idx,shift,rise,eq_comm]

def along (h j : ℕ) (z : ℂ) := ∑' n, z^n * a.degree h j n

theorem along_one (h j : ℕ) : a.along h j 1 = a.C h j := by simp [along,C]

def tiny (z : ℂ) (hz : ‖z‖ < 1/4) : PC.Parameters where
  b := z * a.b
  c := z * a.c
  e := z * a.e
  hb := by rw [norm_mul]; nlinarith [a.hb,norm_nonneg z]
  hc := by rw [norm_mul]; nlinarith [a.hc,norm_nonneg z]
  he := by rw [norm_mul]; nlinarith [a.he,norm_nonneg z]

theorem along_tiny (h j : ℕ) (z : ℂ) (hz : ‖z‖ < 1/4) :
    a.along h j z = (a.tiny z hz).C h j := by
  apply tsum_congr
  intro n
  unfold degree PC.Parameters.degree layer
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  have k : p + q + (n-p-q) = n := by
    have := mem_range.mp hp
    have := mem_range.mp hq
    omega
  simp only [contribution,PC.Parameters.contribution,mon,PC.Parameters.mon,tiny,mul_pow]
  split
  · rw [show z^n = z^p * z^q * z^(n-p-q) by rw [← pow_add,← pow_add,k]]
    ring
  · simp

#print axioms degree_le
#print axioms along_tiny
end Parameters
end
end Bolza.PC.Wide
