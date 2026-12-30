import HFModes
import HWImage
/-! # The length gradient tested against itself

The zero Fourier mode of the gradient restricted to its own cuff
has real part equal to its squared norm divided by √L. Retaining
just this term gives the trace estimate with the same collar mass
as for the annular harmonic direction. -/
namespace Klein.Core.WolpertData
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

structure Gradient (r L : ℝ) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  modes : Modes (√r) L X Y
  variation : r = √L * (modes.coeff 0).re

namespace Gradient
variable {r L : ℝ} (a : Gradient r L)
include a

theorem bound (pos : 0 < L) (len : L ≤ 3.936) (nonneg : 0 ≤ r) : r ≤ 2.601 := by
  have core : ‖a.modes.coeff 0‖^2 ≤ energy L a.X a.Y := by
    have h := a.modes.parseval 0 (by constructor <;> norm_num)
    have o := h.summable.le_tsum 0 (fun _ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le)
    rw [h.tsum_eq,a.modes.core] at o
    simpa using o
  have mode : (a.modes.coeff 0).re^2 ≤ energy L a.X a.Y := by
    rw [Complex.sq_norm,Complex.normSq_apply] at core
    linarith only [core,sq_nonneg (a.modes.coeff 0).im]
  have e : r^2 = L*(a.modes.coeff 0).re^2 := by
    calc
      _ = (√L * (a.modes.coeff 0).re)^2 := congrArg (·^2) a.variation
      _ = _ := by rw [mul_pow,sq_sqrt pos.le]
  have u := a.modes.weighted
  rw [sq_sqrt nonneg] at u
  have cap : 1.51327*r^2 ≤ 3.936*r := by
    have k : 1.51327*(a.modes.coeff 0).re^2 ≤ r := by
      linarith only [u,mul_le_mul_of_nonneg_right mode_lower
        ((sq_nonneg (a.modes.coeff 0).re).trans mode),mode]
    linarith only [e,mul_le_mul_of_nonneg_left k pos.le,mul_le_mul_of_nonneg_right len nonneg]
  by_contra! h
  linarith only [cap,mul_lt_mul_of_pos_right h (by linarith : 0 < r),nonneg]

#print axioms bound
end Gradient
end
end Klein.Core.WolpertData
