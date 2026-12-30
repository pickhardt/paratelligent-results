import MomentGradient
import MomentQCast
import MomentSeed
import MomentQSize

/-! # Local geometric data with no reference to register numbers

The two normalized gradient families use the complex orthonormal
component (1 − |z|²) ∂/∂z. The last family consists of conjugate
quadratic differentials divided by the conformal density. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
open Cert Triangle
attribute [local irreducible] Cub.Trace.reg

def disk (r : TrialIntegrals) (z : ℂ) : Fiber where
  g i := ((1-‖z‖^2:ℝ) : ℂ) * wirtinger (fun v => bareT v i) z / (r.f:ℂ)
  h i := ((1-‖z‖^2:ℝ) : ℂ) * wirtinger (fun v => bareE v i) z / (r.h:ℂ)
  q i := beltrami z i.val / (r.q:ℂ)

private theorem bundle_eq (r : TrialIntegrals) (x y : ℝ) (p : Fiber)
    (hg : p.g = (reference r x y).g) (hh : p.h = (reference r x y).h)
    (hq : p.q = (reference r x y).minus) :
    p.bundle false = (reference r x y).values 0 := by
  have plus : (fun i => -Complex.I * p.q i) = (reference r x y).plus := by
    rw [hq]
    funext i
    simp only [reference,mul_div_assoc]
  have mass : (∑ i, ‖p.q i‖^2)/3 = (reference r x y).density := by
    rw [hq]
    simp only [reference,Cub.Trace.meanMu,norm_div,div_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,← Finset.sum_div]
    ring
  simp only [Fiber.bundle,Bool.false_eq_true,if_false,plus,mass,hg,hh]
  rw [hq]
  rfl

theorem disk_reference (u : gradientTest = true) (v : muTest = true)
    (r : TrialIntegrals) (x y : ℝ) :
    (disk r (cpx (chart P Q (x,y)))).bundle false =
      (reference r x y).values 0 := by
  apply bundle_eq
  · funext i
    simp only [disk,reference,grad_T u,defect,radius]
  · funext i
    simp only [disk,reference,corr_E u,defect,radius]
  · funext i
    simp only [disk,reference,mu_eq v]

#print axioms disk_reference
end
end Bolza.Moment
