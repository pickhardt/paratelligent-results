import KFlux
import KLogBase

/-! # Trace of the logarithmic norm

At the center the coefficient of the logarithmic derivative vanishes.
Only the derivative of the inverse coordinate itself survives.
-/
namespace Bolza.Quasi.Surface.Curv
open Poincare Complex Filter Topology Crossing.DiskOps
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {F H b : ℂ → ℂ}

private theorem bar_trace (h0 : H 0 = 0) (hh : ContDiffAt ℝ 2 H 0) :
    D (-I) (fun w => -(2:ℂ) * H w / gap (H w) * conj (D (-I) H w)) 0 =
      -(2:ℂ) * (‖D (-I) H 0‖ ^ 2 : ℝ) := by
  have a := hh.differentiableAt (by norm_num)
  have g : DifferentiableAt ℝ gap (H 0) :=
    (differentiableAt_id'.mul (show DifferentiableAt ℝ (fun w : ℂ => conj w) (H 0) from
      conjCLE.differentiableAt)).const_sub _
  have i : DifferentiableAt ℝ (fun w => (gap (H w))⁻¹) 0 :=
    (g.comp 0 a).inv (by simp [gap,h0])
  have e : DifferentiableAt ℝ (fun w => conj (D (-I) H w)) 0 :=
    conjCLE.differentiableAt.comp 0 (D_diff _ hh)
  have u := a.const_mul (-(2:ℂ))
  simp only [div_eq_mul_inv]
  rw [D_mul _ (u.mul i) e,D_mul _ u i,D_mul _ (differentiableAt_const _) a,D_const,
    h0,show gap 0 = 1 by simp [gap]]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem flux_trace (h0 : H 0 = 0) (hf : ContDiffAt ℝ 3 F 0) (hh : ContDiffAt ℝ 2 H 0)
    (inv : F ∘ H =ᶠ[𝓝 0] id) (nz : D (-I) F 0 ≠ 0)
    (bel : D I F =ᶠ[𝓝 0] fun z => D (-I) F z * b z)
    (cod : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ b z ∧ D (-I) b z = -connection z * b z) :
    GreenDisk.trace (fun w => Real.log ‖flux F H w‖) = -8 * ‖D (-I) H 0‖^2 := by
  have sm := flux_smooth h0 hf hh
  have n : flux F H 0 ≠ 0 := by simpa [flux,h0,gap] using nz
  have e : (fun w => D I (flux F H) w / flux F H w) =ᶠ[𝓝 0]
      fun w => -(2:ℂ) * H w / gap (H w) * conj (D (-I) H w) := by
    filter_upwards [flux_bar h0 hf hh inv bel cod, sm.continuousAt.eventually_ne n] with w hw hn
    rw [hw,mul_div_cancel_left₀ _ hn]
  rw [log_trace sm n,D_at _ e,bar_trace h0 hh]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  simp
  ring

#print axioms flux_trace
end
end Bolza.Quasi.Surface.Curv
