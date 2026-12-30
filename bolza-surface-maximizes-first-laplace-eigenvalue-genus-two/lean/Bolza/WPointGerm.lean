import SeventeenShortest
import Mathlib.Analysis.Analytic.Basic

/-! # Continuity of a quadratic differential's intrinsic norm

A local holomorphic expression in each centered disk determines a
continuous norm on the whole surface, even if the chart phases are
only measurable in the base point. -/
namespace Bolza.Tube.Centered
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)

include c in
theorem continuous_from_center {F : X → ℝ}
    (h : ∀ x, ContinuousAt (fun z => F (p x z)) 0) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e,he,eq⟩ := c.op x
  have e0 : e 0 = x := by rw [eq,c.center]
  have ht : x ∈ e.target := e0 ▸ e.map_source he
  have inv : e.symm x = 0 := by rw [← e0]; exact e.left_inv he
  have hf : ContinuousAt (fun z => F (p x z)) (e.symm x) := by rw [inv]; exact h x
  apply (hf.comp (e.symm.continuousAt ht)).congr
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  change F (p x (e.symm y)) = F y
  rw [← eq,e.right_inv hy]

include c in
theorem norm_from_analytic {f : X → ℂ}
    (germs : ∀ x, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun z => ‖f (p x z)‖) =ᶠ[𝓝 0] (fun z => (1 - ‖z‖^2)^2 * ‖A z‖)) :
    Continuous (fun x => ‖f x‖) := by
  apply c.continuous_from_center
  intro x
  obtain ⟨A,hA,e⟩ := germs x
  have k : ContinuousAt (fun z : ℂ => (1 - ‖z‖^2)^2) 0 := by fun_prop
  exact (k.mul hA.continuousAt.norm).congr e.symm

#print axioms norm_from_analytic
end
end Bolza.Tube.Centered
