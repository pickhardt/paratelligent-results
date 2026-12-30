import RealFunctions
import RealAreaPoint
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A local x coordinate on each unbranched affine sheet. The square
root is taken at P(z)/P(x), which equals 1 at the point in question
irrespective of the sheet, so its principal branch is analytic there. -/
namespace Bolza.Geo.LocalX
open PeriodSym.Curve GeoProducts Filter Topology Quintic
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1200000

def root (p : Point) (z : ℂ) := ordinate p * (P z / P (abscissa p)) ^ (1/2:ℂ)

def chart (p : Point) (z : ℂ) : Point := basePoint (base.aff (z,root p z))

variable (p : Point) (hp : P (abscissa p) ≠ 0)
include hp

theorem root_center : root p (abscissa p) = ordinate p := by
  rw [root,div_self hp,Complex.one_cpow,mul_one]

theorem center : chart p (abscissa p) = p := by
  rw [chart,root_center p hp]
  cases p with
  | none => exact (hp (by simp [P,abscissa])).elim
  | some q => exact basePoint_aff (q.x,q.y) q.equation

theorem equation (z : ℂ) : root p z ^ 2 = base.f z := by
  rw [root,mul_pow,curve_eq,← Complex.cpow_nat_mul,
    show ((2:ℕ):ℂ) * (1/2:ℂ) = 1 by norm_num,Complex.cpow_one,mul_div_cancel₀ _ hp]
  rfl

theorem analytic : AnalyticAt ℂ (root p) (abscissa p) := by
  have r : DifferentiableOn ℂ (fun z : ℂ => z^(1/2:ℂ)) Complex.slitPlane :=
    fun _ h => (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt.differentiableAt.differentiableWithinAt
  have inSlit : P (abscissa p) / P (abscissa p) ∈ Complex.slitPlane := by
    rw [div_self hp]
    exact Complex.one_mem_slitPlane
  have v : AnalyticAt ℂ (fun z => P z / P (abscissa p)) (abscissa p) :=
    ((analyticAt_id.pow 5).sub analyticAt_id).fun_div analyticAt_const hp
  exact analyticAt_const.mul
    ((r.analyticAt (Complex.isOpen_slitPlane.mem_nhds inSlit)).comp (f := fun z => P z / P (abscissa p)) (x := abscissa p) v)

theorem differentiable (w : functions) :
    DifferentiableAt ℝ (fun z => w (chart p z)) (abscissa p) := by
  have s := functions.finite w (x := id) analyticAt_id (analytic p hp)
    (Filter.Eventually.of_forall (equation p hp))
  exact s.differentiableAt (by simp)

def D (p : Point) (w : functions) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun z => w (chart p z)) (abscissa p)

theorem D_add (w v : functions) : D p (w+v) = D p w + D p v :=
  fderiv_add (differentiable p hp w) (differentiable p hp v)

theorem D_smul (c : ℂ) (w : functions) : D p (c • w) = c • D p w :=
  fderiv_const_smul (differentiable p hp w) c

#print axioms center
#print axioms analytic
#print axioms D_add
#print axioms D_smul
end
end Bolza.Geo.LocalX
