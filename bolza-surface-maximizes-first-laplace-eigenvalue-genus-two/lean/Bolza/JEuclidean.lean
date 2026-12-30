import IGreenSpectral

/-! # The Euclidean equation in a centered disk

The unit disk has conformal density four at the origin. Its ordinary
Euclidean Hessian trace is therefore minus four times the positive
Laplacian in the orthonormal chart. The change of scale uses only
the chart at the point in question. -/
namespace Bolza.Quasi.Surface
open Complex Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {X : Type} {p : X → ℂ → X} {u : X → ℝ}

theorem of_disk_C2 (h : ∀ x, ContDiffAt ℝ 2 (u ∘ p x) 0) : C2 p u := by
  intro x
  have a : ContDiffAt ℝ 2 (u ∘ p x) ((0:ℂ) / 2) := by simpa using h x
  have b : ContDiffAt ℝ 2 (fun z : ℂ => z / 2) 0 := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_id.mul contDiffAt_const
  change ContDiffAt ℝ 2 ((u ∘ p x) ∘ (fun z : ℂ => z / 2)) 0
  exact a.comp 0 b

namespace GreenDisk

theorem trace_twice {f : ℂ → ℝ} (h : ContDiffAt ℝ 2 f 0) :
    trace (f ∘ twice) = 4 * trace f := by
  have one (g : ℂ → ℝ) : flux (fun _ => 1) g = D (-I) (lift g) := by
    funext z
    simp [flux,GreenDisk.lift]
  have e := flux_scale (u:=fun _ => 1) contDiffAt_const h
  change D I (flux (fun _ => 1) (f ∘ twice)) 0 = _ at e
  rw [one,one] at e
  rw [← trace_identity (compose_twice h),← trace_identity h,e]
  norm_num [Complex.mul_re]

end GreenDisk

theorem lap_disk (h : ∀ x, ContDiffAt ℝ 2 (u ∘ p x) 0) (x : X) :
    lap p u x = -(GreenDisk.trace (u ∘ p x)) / 4 := by
  change -GreenDisk.trace (chart p u x) = _
  rw [GreenDisk.charts u p x,GreenDisk.trace_twice (of_disk_C2 h x)]
  ring

#print axioms of_disk_C2
#print axioms lap_disk
end
end Bolza.Quasi.Surface
