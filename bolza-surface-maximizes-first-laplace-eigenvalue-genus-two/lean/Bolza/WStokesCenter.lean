import WStokesAtlas
import SeventeenShortest

/-! # The centered tangent cocycle

Calculate the tangent in the given Poincaré charts. The metric
compatibility required by the Stokes argument follows from the actual
change of center. -/
namespace Bolza.Poincare
open Tube MeasureTheory Metric Filter Topology Complex
open scoped ComplexConjugate Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}

theorem deriv_shift {b r : ℂ} (h : b ∈ ball (0:ℂ) 1) :
    deriv (shift b r) b = r / gap b := by
  have k := (((hasDerivAt_id' b).sub_const b).div
    (((hasDerivAt_id' b).const_mul (star b)).const_sub 1)
    (shift_denom h h)).const_mul r
  unfold shift
  rw [k.deriv]
  have hg : gap b = 1 - star b * b := by rw [gap,mul_comm]; rfl
  rw [hg,one_mul,sub_self,zero_mul,sub_zero,sq,div_mul_eq_div_div,div_self (shift_denom h h),mul_one_div]

theorem shift_metric {b r : ℂ} (h : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1) :
    metricInv b * deriv (shift b r) b * conj (deriv (shift b r) b) = metricInv 0 := by
  have g : conj (gap b) = gap b := by
    simp [gap,mul_conj]
  have rn : r * conj r = 1 := by rw [mul_conj,normSq_eq_norm_sq,hr]; norm_num
  rw [deriv_shift h,map_div₀,g,metricInv,metricInv,show gap 0 = 1 by simp [gap]]
  have m := gap_ne (show ‖b‖ < 1 by simpa only [mem_ball,dist_zero_right] using h)
  field_simp
  linear_combination 4 * gap b * gap b * rn

namespace Center
variable (c : Tube.Centered p)

def phase (x : X) (z : ℂ) :=
  if h : z ∈ ball (0:ℂ) 1 then (c.move x z h).choose else 1

theorem unit (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : ‖phase c x z‖ = 1 := by
  rw [phase,dif_pos hz]
  exact (c.move x z hz).choose_spec.1

def transition (x : X) (z : ℂ) := shift z (phase c x z)

theorem change (x : X) {z w : ℂ} (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) :
    p (p x z) (transition c x z w) = p x w := by
  rw [transition,phase,dif_pos hz]
  exact (c.move x z hz).choose_spec.2 w hw

variable [MeasurableSpace X]

/-- The boundaryless Stokes input in the same charts as the trials. -/
def Stokes (μ : Measure X) : Prop :=
  ∀ ω : X → ℂ → ℂ, (∀ x, ContDiffAt ℝ 1 (ω x) 0) →
    (∀ x, ∀ᶠ z in 𝓝 (0:ℂ), ω x z = deriv (transition c x z) z * ω (p x z) 0) →
    Integrable (fun x => (lower (ω x) 0).re) μ ∧
      (∫ x, (lower (ω x) 0).re ∂μ) = 0

def atlas {μ : Measure X} (s : Stokes c μ) : Atlas μ where
  p := p
  tangent x z := deriv (transition c x z) z
  metric x := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with z hz
    exact shift_metric hz (unit c x hz)
  stokes := s

#print axioms atlas
#print axioms change
end Center
end
end Bolza.Poincare
