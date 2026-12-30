import JLocalBase
import JChart

/-! # Curvature and Laplacian laws for centered fields

The transition laws transfer the centered calculation to each point of the
surface. Only two derivatives are required, even for scalar eigenfunctions. -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
  {c : Tube.Centered p} {f : X → ℂ} {n : ℕ}

theorem comm (h : Reg c 2 (n+1) f) :
    L c (n+2) (R c (n+1) f) = R c n (L c (n+1) f) + (2*((n:ℝ)+1)) • f := by
  have h₁ : Reg c 1 (n+1) f := fun x => (h x).of_le (by norm_num)
  funext x
  rw [L,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
    D_at I (h₁.raise_chart x),R,D_at (-I) (h₁.lower_chart x),comm_origin _ (h x),origin]
  push_cast
  rfl

open Quasi.Surface Quasi.Surface.GreenDisk

theorem laplacian {f : X → ℝ} (a : ℝ) (h : C2 p f) :
    L c 1 (R c 0 (fun x => ((a * f x : ℝ) : ℂ))) = (fun x => ((a * lap p f x : ℝ) : ℂ)) := by
  let g (x : X) : ℂ := a * f x
  have e (x : X) : localF c 0 g x = fun z => (a:ℂ) * lift (f ∘ p x) z := by
    rw [zero]
    funext z
    simp [g,GreenDisk.lift]
  have h₁ : Reg c 1 0 g := by
    intro x
    rw [e]
    exact contDiffAt_const.mul ((smooth_lift (disk_two h x)).of_le (by norm_num))
  funext x
  simp only [Complex.ofReal_mul]
  change L c 1 (R c 0 g) x = _
  have t : D (-I) (localF c 0 g x) =ᶠ[𝓝 0]
      fun z => (a:ℂ) * D (-I) (lift (f ∘ p x)) z := by
    rw [e]
    filter_upwards [(disk_two h x).eventually (by norm_num)] with z hz
    rw [D_mul _ (differentiableAt_const _) (lift_diff (hz.differentiableAt (by norm_num))),
      D_const,mul_zero,add_zero]
  have s : raiseLocal 0 (localF c 0 g x) = D (-I) (localF c 0 g x) := by
    funext z
    simp [raiseLocal]
  rw [L,D_at I (h₁.raise_chart x),s,D_at I t,D_mul _ (differentiableAt_const _)
    (D_diff _ (smooth_lift (disk_two h x))),D_const,mul_zero,add_zero,
    ← lap_origin c h x,mul_neg]

#print axioms comm
#print axioms laplacian
end
end Bolza.Crossing.DiskOps

