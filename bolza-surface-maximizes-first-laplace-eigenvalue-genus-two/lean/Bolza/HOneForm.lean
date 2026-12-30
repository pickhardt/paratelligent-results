import HRepeated
import HBlendRead
import HBlendChain
import WPointGerm

/-! # Uniformly bounded jets of a holomorphic one-form

The scalar f is in the centered unit frame. Its expression in any other
disk coordinate is determined by the derivative of the change of
center. Its norm at the origin is continuous without any continuity
assumption on the choices of frame. -/
namespace Bolza.Crossing
open MeasureTheory Metric Topology Filter Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)

def diskForm (f : X → ℂ) (x : X) (z : ℂ) :=
  deriv (transition c x z) z * f (p x z)

theorem diskForm_zero (f : X → ℂ) (x : X) : diskForm c f x 0 = f x := by
  rw [diskForm,transition_at_origin,c.center,one_mul]

theorem diskForm_law (f : X → ℂ) (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    f (p x z) = star (phase c x z) * ((1 - ‖z‖^2 : ℝ) : ℂ) * diskForm c f x z := by
  have u : star (phase c x z) * phase c x z = 1 := by
    rw [Complex.star_def,Complex.conj_mul',unit c x hz]; norm_num
  have k : gap z = ((1-‖z‖^2 : ℝ) : ℂ) := by
    rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.ofReal_one]
  rw [diskForm,transition,deriv_shift hz,← k,← mul_assoc,
    mul_assoc (star _),mul_div_cancel₀ _ (gap_ne (show ‖z‖ < 1 by simpa using hz)),u,one_mul]

structure OneForm [MeasurableSpace X] where
  value : X → ℂ
  measurable : Measurable value
  hol : ∀ x, AnalyticOnNhd ℂ (diskForm c value x) (ball (0:ℂ) 1)

namespace OneForm
variable [MeasurableSpace X] {c} (a : OneForm c)

theorem mass_at (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖a.value (p x z)‖ = (1-‖z‖^2) * ‖diskForm c a.value x z‖ := by
  have b : ‖z‖ < 1 := by simpa using hz
  rw [diskForm_law c a.value x hz,norm_mul,norm_mul,norm_star,unit c x hz,
    one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr
      (pow_lt_one₀ (norm_nonneg _) b (by decide : 2 ≠ 0)))]

theorem continuous_norm : Continuous (fun x => ‖a.value x‖) := by
  apply c.continuous_from_center
  intro x
  have u : ContinuousAt (fun z : ℂ => 1 - ‖z‖^2) 0 := by fun_prop
  apply (u.mul (a.hol x 0 (mem_ball_self one_pos)).continuousAt.norm).congr
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  exact (a.mass_at x hz).symm

variable [CompactSpace X]

theorem uniform (R : ℝ) (hr : 0 < R) (h : R < 1) :
    ∃ C : ℝ, ∀ x, ∀ z ∈ ball (0:ℂ) R, ‖diskForm c a.value x z‖ ≤ C := by
  obtain ⟨C,k⟩ := (isCompact_range a.continuous_norm).bddAbove
  refine ⟨C / (1-R^2),fun x z hz => ?_⟩
  have b : ‖z‖ < R := by simpa using hz
  rw [le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hr.le h (by decide : 2 ≠ 0))),mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) b.le 2) 1) (norm_nonneg _))
  rw [← a.mass_at x (ball_subset_ball h.le hz)]
  exact k (Set.mem_range_self _)

def jet (r : ℕ) (x : X) := repeated (diskForm c a.value x) r 0 / 2^r

omit [CompactSpace X] in
theorem jet_zero (x : X) : a.jet 0 x = a.value x := by
  rw [jet,repeated,diskForm_zero,pow_zero,div_one]

variable [BorelSpace X] (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
include m

theorem jet_meas (r : ℕ) : Measurable (a.jet r) := by
  have h : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => diskForm c a.value x z) := by
    filter_upwards [phase_measurable c m,m,ball_mem_nhds (0:ℂ) one_pos] with z hz k b
    simp only [diskForm,transition,deriv_shift b]
    exact (hz.div_const _).mul (a.measurable.comp k)
  exact (repeated_measurable _ a.hol h r).self_of_nhds.div_const _

theorem jet_mem (μ : Measure X) [IsFiniteMeasure μ] (r : ℕ) : MemLp (a.jet r) ⊤ μ := by
  obtain ⟨C,k⟩ := cauchy_uniform _ a.hol a.uniform r (1/2) (by norm_num) (by norm_num)
  apply MemLp.of_bound (a.jet_meas m r).aestronglyMeasurable (C/‖(2:ℂ)^r‖)
  filter_upwards with x
  rw [jet,norm_div]
  exact div_le_div_of_nonneg_right (k x 0 (mem_ball_self (by norm_num))) (norm_nonneg _)

end OneForm
end
end Bolza.Crossing
