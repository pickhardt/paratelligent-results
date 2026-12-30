import SixteenPolar
import SixteenTransfer

/-! # Integrating weighted tests on embedded disks

The Euclidean polar Jacobian in squared radius contributes π when
the angular variable has mass one. This cancels the factor 1/π in
the genus-two probability density, leaving (1-t)⁻².
-/
namespace Bolza.Disk
open Real Metric MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000

theorem average_one (t : ℝ) : average (fun _ => 1) t = 1 := by
  rw [average, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    div_self (by positivity)]

theorem average_den (w : ℝ → ℝ) (f : ℂ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    π * average (fun z => den z * (w (‖z‖^2) * f z)) t =
      w t / (1-t)^2 * average f t := by
  unfold average
  simp only [den, norm_circleMap_zero, abs_of_nonneg (Real.sqrt_nonneg t),
    Real.sq_sqrt ht, intervalIntegral.integral_const_mul]
  have eq (x y z : ℝ) : π * ((1/(π*x)*(y*z))/(2*π)) = y / x * (z/(2*π)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = (π*π⁻¹)*(y*x⁻¹ * (z * (π⁻¹*2⁻¹))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ Real.pi_pos.ne', one_mul]
  exact eq _ _ _

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} {p : ℂ → X}

theorem Chart.weighted (h : Chart ν p) {b : ℝ} (hb : 0 ≤ b) (hlt : b < 1)
    (hinj : Set.InjOn p (patch b)) (w : ℝ → ℝ) (hw : Continuous w)
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.ball 0 1)) :
    Integrable (extend p b (fun z => w (‖z‖^2) * f z)) ν ∧
    (∫ y, extend p b (fun z => w (‖z‖^2) * f z) y ∂ν) =
      ∫ t in (0:ℝ)..b, w t / (1-t)^2 * average f t := by
  have hg : ContinuousOn (fun z : ℂ => w (‖z‖^2) * f z) (ball 0 1) :=
    (hw.comp (continuous_norm.pow 2)).continuousOn.mul hf
  obtain ⟨hi,he⟩ := h.integral hb hlt hinj hg
  refine ⟨hi,?_⟩
  rw [he, patch, polar hb hlt (den_cont.mul hg), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb] at ht
  exact average_den w f t ht.1

theorem Chart.radial (h : Chart ν p) {b : ℝ} (hb : 0 ≤ b) (hlt : b < 1)
    (hinj : Set.InjOn p (patch b)) (w : ℝ → ℝ) (hw : Continuous w) :
    Integrable (extend p b (fun z => w (‖z‖^2))) ν ∧
    (∫ y, extend p b (fun z => w (‖z‖^2)) y ∂ν) =
      ∫ t in (0:ℝ)..b, w t / (1-t)^2 := by
  simpa only [average_one, mul_one] using
    h.weighted hb hlt hinj w hw (f := fun _ => 1) continuousOn_const

#print axioms Chart.weighted
#print axioms Chart.radial
end
end Bolza.Disk
