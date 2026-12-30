import CSFirst
import SysMoments
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # A nonexpanding volume coordinate
Only sublevel volumes of a distance function enter this comparison.
-/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Klein.Sys
theorem radius_pos : 0 < R := by norm_num [R]
theorem sinh_pos_R : 0 < sinh R := sinh_pos_iff.mpr radius_pos

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
def area (μ : Measure X) (ρ : X → ℝ) (t : ℝ) := μ.real {x | ρ x ≤ t}

structure Profile (μ : Measure X) (ρ : X → ℝ) (K : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  short : LipschitzWith 1 ρ
  pos : 0 < K
  total : μ.real univ = K * sinh R
  cap : ∀ t : ℝ, 0 ≤ t → area μ ρ t ≤ K * sinh t
  ratio : ∀ s t : ℝ, 0 < s → s ≤ t →
    area μ ρ t * sinh s ≤ area μ ρ s * sinh t

namespace Profile
variable {μ : Measure X} {ρ : X → ℝ} {K : ℝ} (h : Profile μ ρ K)
def transfer (_ : Profile μ ρ K) (s : ℝ) := arsinh (area μ ρ s / K)
theorem recovers (s : ℝ) : K * sinh (h.transfer s) = area μ ρ s := by
  rw [transfer,sinh_arsinh,mul_div_cancel₀ _ h.pos.ne']
theorem positive (s : ℝ) : 0 ≤ h.transfer s :=
  arsinh_nonneg_iff.mpr (div_nonneg measureReal_nonneg h.pos.le)
theorem le_id {s : ℝ} (hs : 0 ≤ s) : h.transfer s ≤ s := by
  apply sinh_le_sinh.mp
  apply le_of_mul_le_mul_left _ h.pos
  rw [h.recovers]
  exact h.cap _ hs
theorem start : h.transfer 0 = 0 := le_antisymm (h.le_id le_rfl) (h.positive 0)

variable [IsFiniteMeasure μ]
theorem mono : Monotone h.transfer := by
  intro s t st
  exact arsinh_le_arsinh.mpr (div_le_div_of_nonneg_right
    (measureReal_mono (fun _ hx => le_trans hx st)) h.pos.le)
theorem upper (s : ℝ) : h.transfer s ≤ R := by
  apply sinh_le_sinh.mp
  apply le_of_mul_le_mul_left _ h.pos
  rw [h.recovers,← h.total]
  exact measureReal_mono (subset_univ _)

omit [IsFiniteMeasure μ] in
theorem increment (s t : ℝ) (hs : 0 ≤ s) (st : s ≤ t) :
    h.transfer t - h.transfer s ≤ t - s := by
  rcases hs.eq_or_lt with z|p
  · subst s
    rw [h.start]
    exact sub_le_sub_right (h.le_id st) _
  have a := h.ratio s t p st
  rw [← h.recovers,← h.recovers,mul_assoc,mul_assoc] at a
  have b := le_of_mul_le_mul_left a h.pos
  have c : 0 ≤ sinh (t-s)*sinh (s-h.transfer s) :=
    mul_nonneg (sinh_nonneg_iff.mpr (sub_nonneg.mpr st))
      (sinh_nonneg_iff.mpr (sub_nonneg.mpr (h.le_id hs)))
  rw [sub_le_iff_le_add',← sinh_le_sinh]
  apply le_of_mul_le_mul_right _ (sinh_pos_iff.mpr p)
  apply b.trans
  rw [show sinh t = sinh (s+(t-s)) by rw [add_sub_cancel],sinh_add,sinh_add]
  rw [sinh_sub s] at c
  linarith only [c]

theorem contraction : LipschitzWith 1 h.transfer := by
  apply LipschitzWith.of_dist_le_mul
  have aux (s t : ℝ) (st : s ≤ t) : dist (h.transfer s) (h.transfer t) ≤ dist s t := by
    rw [Real.dist_eq,Real.dist_eq,abs_sub_comm,abs_sub_comm s,
      abs_of_nonneg (sub_nonneg.mpr (h.mono st)),abs_of_nonneg (sub_nonneg.mpr st)]
    rcases le_total 0 s with hs|hs
    · exact h.increment s t hs st
    have hs0 := le_antisymm ((h.mono hs).trans_eq h.start) (h.positive _)
    rw [hs0,sub_zero]
    rcases le_total 0 t with ht|ht
    · exact (h.le_id ht).trans ((le_sub_self_iff _).mpr hs)
    · exact ((h.mono ht).trans_eq h.start).trans (sub_nonneg.mpr st)
  intro s t
  rw [NNReal.coe_one,one_mul]
  rcases le_total s t with hst|hst
  · exact aux s t hst
  · rw [dist_comm,dist_comm s]
    exact aux t s hst
end Profile
#print axioms Profile.contraction
end
end Klein.Hexagonal.Tubes
