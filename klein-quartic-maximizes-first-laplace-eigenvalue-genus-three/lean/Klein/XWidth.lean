import XSpeed
import XPullback
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
/-! A smooth one-sided cutoff supported strictly inside the full collar. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

open Real
def width : ℝ := arctan (sinh 0.98) / 2
theorem width_pos : 0 < width := by
  have h : 0 < sinh 0.98 := by simpa using sinh_strictMono (by norm_num : (0:ℝ) < 0.98)
  have k : 0 < arctan (sinh 0.98) := by simpa using arctan_strictMono h
  exact half_pos k

theorem narrow : width ≤ arctan (sinh 0.98) := by
  have a := width_pos
  unfold width at *
  linarith

def cutoff (t : ℝ) := Real.smoothTransition (1 - t / width)
theorem cutoff_smooth : ContDiff ℝ 2 cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

def collar (g : ℝ) : Gallery.Collar g where
  L := mark 18
  R := width
  length := mark_pos
  width := width_pos
  density r := (Real.cos r)⁻¹
  cutoff t := cutoff t
  rate t := Complex.ofReal (_root_.deriv cutoff t : ℝ)
  left := by simp [cutoff,Real.smoothTransition.one]
  right := by simp [cutoff,div_self width_pos.ne',Real.smoothTransition.zero]
  diff r _ := (cutoff_smooth.differentiable (by norm_num) r).hasDerivAt.ofReal_comp
  smooth := Complex.continuous_ofReal.comp (cutoff_smooth.continuous_deriv (by norm_num))

theorem real_rate (g r : ℝ) : (((collar g).rate r).re : ℂ) = (collar g).rate r := rfl

#print axioms collar
#print axioms narrow
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
