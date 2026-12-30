import JBasic
import IGreenCalculus

/-! # Center values of the commutator and the scalar Laplacian

The mixed derivatives commute. At the center the derivative of the inverse
metric vanishes and the antiholomorphic derivative of the connection is two.
For a real field the mixed derivative is real by symmetry, so the Green
identity at the correct disk scale determines its entire complex value. -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


variable {F G : ℂ → ℂ} {z : ℂ}

theorem D_at (k : ℂ) (e : F =ᶠ[𝓝 z] G) : D k F z = D k G z := by
  unfold D
  rw [e.fderiv_eq]

private theorem connection_origin : D I connection 0 = 2 := by
  have e := connection_bar (z := 0) (by simp)
  rw [show metricInv 0 = 1/4 by simp [metricInv,gap]] at e
  linear_combination 4 * e

theorem comm_origin (n : ℕ) (h : ContDiffAt ℝ 2 F 0) :
    -D I (raiseLocal n F) 0 = D (-I) (lowerLocal F) 0 + (2 * (n:ℂ)) * F 0 := by
  have dconj : DifferentiableAt ℝ (fun w : ℂ => conj w) 0 := conjCLE.differentiableAt
  have gap_diff : DifferentiableAt ℝ gap 0 := (differentiableAt_id'.mul dconj).const_sub _
  have dc : DifferentiableAt ℝ connection 0 :=
    (dconj.const_mul _).mul (gap_diff.inv (by simp [gap]))
  have df := h.differentiableAt (by norm_num)
  have l : lowerLocal F = fun z => 0 - (gap z * gap z) * D I F z := by
    funext z
    simp [lowerLocal,pow_two]
  rw [l]
  unfold raiseLocal
  rw [D_sub I (D_diff _ h) ((dc.const_mul _).mul df),
    D_mul I (dc.const_mul _) df, D_mul I (differentiableAt_const _) dc,
    D_sub (-I) (differentiableAt_const _) ((gap_diff.mul gap_diff).mul (D_diff I h)),
    D_mul (-I) (gap_diff.mul gap_diff) (D_diff I h),D_mul (-I) gap_diff gap_diff,
    D_const,D_const,connection_origin,gapHol,D_commute I (-I) h,
    show connection 0 = 0 by simp [connection],show gap 0 = 1 by simp [gap],map_zero]
  ring

private theorem conjugate_D (k : ℂ) (h : DifferentiableAt ℝ F z) :
    conj (D k F z) = D (conj k) (conjCLE ∘ F) z := by
  unfold D
  rw [fderiv_comp z conjCLE.differentiableAt h,conjCLE.fderiv]
  simp [map_add,map_mul,map_ofNat]

open Quasi.Surface Quasi.Surface.GreenDisk

private theorem mixed_real {u : ℂ → ℝ} (h : ContDiffAt ℝ 2 u 0) :
    conj (D I (D (-I) (lift u)) 0) = D I (D (-I) (lift u)) 0 := by
  have e : conjCLE ∘ D (-I) (lift u) =ᶠ[𝓝 0] D I (lift u) := by
    filter_upwards [h.eventually (by norm_num)] with w hw
    change conj (D (-I) (lift u) w) = _
    rw [conjugate_D _ (lift_diff (hw.differentiableAt (by norm_num))),map_neg,conj_I,neg_neg,
      show conjCLE ∘ lift u = lift u by funext z; simp [GreenDisk.lift]]
  rw [conjugate_D _ (D_diff _ (smooth_lift h)),conj_I,D_at _ e,
    D_commute (-I) I (smooth_lift h)]

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
include c in
theorem lap_origin {f : X → ℝ} (h : C2 p f) (x : X) :
    -D I (D (-I) (lift (f ∘ p x))) 0 = (lap p f x : ℂ) := by
  have ht : Tube.COne (Tube.scaled p) (fun _ => 1) (fun _ => 0) := by
    intro y
    refine ⟨contDiffAt_const,?_⟩
    rw [map_zero]
    exact hasFDerivAt_const _ _
  have e := divergence_value c h ht x
  have a : field p (fun _ => 1) f x = D (-I) (lift (f ∘ p x)) := by
    funext z
    simp [field,flux,show lift (((fun _ : X => (1:ℝ))) ∘ p x) z = 1 by simp [GreenDisk.lift]]
  rw [divergence,a,lower,show metricInv 0 = 1/4 by simp [metricInv,gap],
    inner_zero_left,one_mul,zero_sub] at e
  have b := mixed_real (disk_two h x)
  apply Complex.ext
  · simp [Complex.mul_re] at e
    simp
    linarith
  · have m := congrArg Complex.im b
    simp at m
    simp
    linarith

#print axioms comm_origin
#print axioms lap_origin
end
end Bolza.Crossing.DiskOps

