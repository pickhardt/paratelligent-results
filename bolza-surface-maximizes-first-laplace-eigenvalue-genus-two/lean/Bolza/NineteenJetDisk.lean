import NineteenJetPower
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Local polynomial jets under conformal changes of coordinates

Analyticity gives harmonic coordinate functions. The metric normalization
of the complex derivative fixes both gradient lengths. -/
namespace Bolza.Quasi.Lens.DiskMap
open Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {Z : ℂ → ℂ} {x z : ℂ}

theorem direction (A : ℂ →L[ℝ] ℝ) (u : ℂ) (e : AnalyticAt ℂ Z x) :
    dir u (fun p => A (Z p)) x = A (u * deriv Z x) := by
  have b := e.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have a : HasFDerivAt A A (Z x) := A.hasFDerivAt
  unfold dir
  rw [show (fun p => A (Z p)) = A ∘ Z by rfl,(a.comp x b).fderiv]
  rfl

theorem twice (A : ℂ →L[ℝ] ℝ) (u : ℂ) (e : AnalyticAt ℂ Z x) :
    dir u (dir u (fun p => A (Z p))) x = A (u * (u * deriv (deriv Z) x)) := by
  let B := A.comp (ContinuousLinearMap.mul ℝ ℂ u)
  have h : dir u (fun p => A (Z p)) =ᶠ[𝓝 x] (fun p => B (deriv Z p)) := by
    filter_upwards [e.eventually_analyticAt] with y hy
    exact direction A u hy
  exact (dir_congr u h).eq_of_nhds.trans (direction B u e.deriv)

theorem harmonic (A : ℂ →L[ℝ] ℝ) (e : AnalyticAt ℂ Z 0) :
    AtJet (fun p => A (Z p)) ⟨A (Z 0),⟨A (deriv Z 0),A (Complex.I * deriv Z 0)⟩,0⟩ := by
  have f : ContDiffAt ℝ 2 Z 0 := e.contDiffAt.restrict_scalars ℝ
  refine ⟨A.contDiff.contDiffAt.comp 0 f,?_⟩
  unfold chartJet
  rw [twice A 1 e, twice A Complex.I e,direction A 1 e,direction A Complex.I e,
    one_mul,one_mul,one_mul,← mul_assoc Complex.I Complex.I,Complex.I_mul_I]
  simp

def holomorphic (e : AnalyticAt ℂ Z 0) (center : Z 0 = z)
    (metric : ‖deriv Z 0‖^2 = (1-‖z‖^2)^2/4) : DiskMap Z z where
  U := ⟨(deriv Z 0).re,-(deriv Z 0).im⟩
  V := ⟨(deriv Z 0).im,(deriv Z 0).re⟩
  center := center
  x := by simpa [center,Complex.mul_re] using harmonic Complex.reCLM e
  y := by simpa [center,Complex.mul_im] using harmonic Complex.imCLM e
  xx := by rw [← metric,real_inner_self_eq_norm_sq,Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]; simp
  yy := by rw [← metric,real_inner_self_eq_norm_sq,Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]; simp [add_comm]
  xy := by simp [Complex.inner,Complex.mul_re,mul_comm]

def reflected (d : DiskMap Z z) : DiskMap (fun p => star (Z p)) (star z) where
  U := d.U
  V := -d.V
  center := by rw [d.center]
  x := by simpa [Complex.star_def] using d.x
  y := by simpa [Complex.star_def] using (AtJet.constant 0).minus d.y
  xx := by rw [norm_star]; exact d.xx
  yy := by rw [norm_star,inner_neg_left,inner_neg_right,neg_neg]; exact d.yy
  xy := by rw [inner_neg_right,d.xy,neg_zero]

#print axioms holomorphic
#print axioms reflected
end
end Bolza.Quasi.Lens.DiskMap
