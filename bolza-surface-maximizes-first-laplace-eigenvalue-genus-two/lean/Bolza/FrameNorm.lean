import FrameFields
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smoothness of the norm of a nonvanishing complex coefficient. -/
namespace Bolza.Geo.ChartFrame
open scoped ComplexConjugate ContDiff
noncomputable section

theorem smooth_sq {f : ℂ → ℂ} {t : ℂ} (hf : ContDiffAt ℝ ∞ f t) :
    ContDiffAt ℝ ∞ (fun z => ‖f z‖^2) t := by
  have c : ContDiffAt ℝ ∞ (fun z => conj (f z)) t :=
    Complex.conjCLE.contDiff.contDiffAt.comp t hf
  have h : ContDiffAt ℝ ∞ (fun z => (f z * conj (f z)).re) t :=
    Complex.reCLM.contDiff.contDiffAt.comp t (hf.mul c)
  simpa only [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm] using h

theorem smooth_norm {f : ℂ → ℂ} {t : ℂ} (hf : ContDiffAt ℝ ∞ f t) (ne : f t ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => (‖f z‖ : ℂ)) t := by
  have h : ContDiffAt ℝ ∞ (fun z => ‖f z‖) t := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      (smooth_sq hf).sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp t h

#print axioms smooth_norm
end
end Bolza.Geo.ChartFrame
