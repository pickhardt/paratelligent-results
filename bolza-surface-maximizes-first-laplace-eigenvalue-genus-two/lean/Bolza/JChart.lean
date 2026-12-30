import JChartTransition

/-! # Differentiability of the two disk operators

The transformation formulas identify their local coefficients with ordinary
first-order operators. Thus no smooth dependence on the choice of phase
at the moving center is needed.
-/
namespace Bolza.Crossing.DiskOps
open Poincare Complex Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000

variable {k : WithTop ℕ∞}

private theorem gap_smooth : ContDiffAt ℝ k gap 0 :=
  contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)

private theorem connection_smooth : ContDiffAt ℝ k connection 0 :=
  (contDiffAt_const.mul conjCLE.contDiff.contDiffAt).mul
    (gap_smooth.inv (by simp [gap]))

private theorem diff_smooth (v : ℂ) {F : ℂ → ℂ} (h : ContDiffAt ℝ (k+1) F 0) :
    ContDiffAt ℝ k (D v F) 0 := by
  have a := h.fderiv_right (m:=k) le_rfl
  exact ((a.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (a.clm_apply contDiffAt_const))).mul contDiffAt_const

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p} {f : X → ℂ} {n : ℕ}

theorem Reg.up (h : Reg c (k+1) n f) : Reg c k (n+1) (R c n f) := by
  have h₁ : Reg c 1 n f := fun x => (h x).of_le le_add_self
  intro x
  refine ContDiffAt.congr_of_eventuallyEq ?_ (h₁.raise_chart x)
  exact (diff_smooth (-I) (h x)).sub
    ((contDiffAt_const.mul connection_smooth).mul ((h x).of_le le_self_add))

theorem Reg.low (h : Reg c (k+1) (n+1) f) : Reg c k n (L c (n+1) f) := by
  have h₁ : Reg c 1 (n+1) f := fun x => (h x).of_le le_add_self
  intro x
  refine ContDiffAt.congr_of_eventuallyEq ?_ (h₁.lower_chart x)
  exact ((gap_smooth.pow 2).mul (diff_smooth I (h x))).neg

#print axioms Reg.up
#print axioms Reg.low
end
end Bolza.Crossing.DiskOps
