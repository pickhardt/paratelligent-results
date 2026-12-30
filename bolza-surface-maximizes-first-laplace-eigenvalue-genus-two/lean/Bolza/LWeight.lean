import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! # A radial weight with a plateau in squared radius

The central hole permits division by the complex displacement in
the primitive of a difference of dilates.
-/
namespace Bolza.WeakRank
open Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

def cutoff : ContDiffBump (0.196:ℝ) :=
  ⟨0.194,0.195,by norm_num,by norm_num⟩

def g (t : ℝ) := cutoff t * (1-t)^2

theorem smooth : ContDiff ℝ 2 g :=
  cutoff.contDiff.mul ((contDiff_const.sub contDiff_id).pow 2)

theorem pos (t : ℝ) : 0 ≤ g t := mul_nonneg cutoff.nonneg (sq_nonneg _)

theorem cap (t : ℝ) : g t ≤ (1-t)^2 :=
  mul_le_of_le_one_left (sq_nonneg _) cutoff.le_one

theorem support {t : ℝ} (h : t ≤ 0.001 ∨ 0.4 ≤ t) : g t = 0 := by
  have d : cutoff.rOut ≤ dist t 0.196 := by
    rw [Real.dist_eq]
    change 0.195 ≤ _
    rcases h with a|a
    · linarith [neg_le_abs (t - 0.196)]
    · linarith [le_abs_self (t - 0.196)]
  rw [g,cutoff.zero_of_le_dist d,zero_mul]

theorem cut (t : ℝ) (h : 0.4 ≤ t) : g t = 0 := support (.inr h)

theorem hole : g =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 0.001 by norm_num)] with t ht
  exact support (.inl (le_of_lt ht))

theorem bound (t : ℝ) : g t ≤ 1 := by
  by_cases h : t ≤ 0.001 ∨ 0.4 ≤ t
  · rw [support h]; exact zero_le_one
  push_neg at h
  exact (cap _).trans (by nlinarith [h.1,h.2])

theorem plateau {t : ℝ} (ht : t ∈ Icc (0.002:ℝ) 0.39) : g t = (1-t)^2 := by
  rw [g,cutoff.one_of_mem_closedBall,one_mul]
  rw [mem_closedBall,Real.dist_eq,abs_le]
  change -0.194 ≤ _ ∧ _ ≤ 0.194
  constructor <;> linarith [ht.1,ht.2]

theorem shifted {z a : ℂ} (ha : ‖a‖ < 0.001) (hz : ‖z‖^2 ≤ 0.41) :
    g (‖z-a‖^2) ≤ 1.01 * (1-‖z‖^2)^2 := by
  apply (cap _).trans
  have b : ‖z‖ < 0.65 := by nlinarith
  have d : ‖z-a‖ ≤ 0.651 := by linarith [norm_sub_le z a]
  have dn := norm_nonneg (z-a)
  have h : ‖z‖ ≤ ‖z-a‖ + 0.001 := by
    linarith [norm_sub_norm_le z a]
  have j : 1-‖z-a‖^2 ≤ 1.004 * (1-‖z‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have e := pow_le_pow_left₀ (show 0 ≤ 1-‖z-a‖^2 by nlinarith) j 2
  nlinarith [sq_nonneg (1-‖z‖^2)]

#print axioms shifted
end
end Bolza.WeakRank
