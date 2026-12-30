import GWeakTest
import GTensorChange
import GTensorField
import WGreen

/-! # Weak curvature equation for the chart gradient -/
namespace Bolza.Quasi.Surface
open MeasureTheory Green Deformation
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    (h : Patches q)

local notation "L" => ContinuousMap.toLp 2 (area ν) ℝ
local notation "D" => gradientGraph (area ν) p

include h in
theorem chart_gradient {u : C(X,ℝ)} (hu : C2 p u) :
    ∃ du : Lp ℂ 2 (area ν), (du : X → ℂ) =ᵐ[area ν] grad p u ∧ (L u,du) ∈ (D).space := by
  have hm : MemLp (grad p u) 2 (area ν) :=
    (memLp_two_iff_integrable_sq_norm (hu.measurable_grad u.continuous.measurable
      h.meas).aestronglyMeasurable).mpr (continuous_int (q.res.calculus.intrinsic _ hu).2.1)
  refine ⟨hm.toLp _,hm.coeFn_toLp,?_⟩
  apply (smoothPairs (area ν) p).le_topologicalClosure
  exact ⟨u,hu,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (area ν) u,hm.coeFn_toLp⟩

variable {r : X → ℂ → X} {t : ℝ} {u m : C(X,ℝ)}
    {bel : X → ℂ} (ch : Change p r bel u) (hu : C2 p u)
    (hm : ∀ x, m x = jac (bel x) (u x))
    (ht : 0 < t) (hT : t ≤ 0.04)
    (hb : ∀ x, ‖bel x‖ ≤ 0.535*t) (mb : AEStronglyMeasurable bel (area ν))

omit [T2Space X] in
include ch hu hm in
theorem chart_test (du : Lp ℂ 2 (area ν)) (rep : (du : X → ℂ) =ᵐ[area ν] grad p u)
    (law : ∀ f, C2 p f →
      (∫ x, m x * ⟪grad r u x,grad r f x⟫_ℝ ∂area ν) =
        ∫ x, (1-m x) * f x ∂area ν) :
    ∀ v ∈ (D).space,
      ⟪du + Tensor.field (area ν) ht hT bel hb mb du,v.2⟫_ℝ = ⟪L (1-m),v.1⟫_ℝ := by
  apply gradientGraph_test
  rintro v ⟨f,hf,rep₁,rep₂⟩
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  refine Eq.trans ?_ ((law f hf).trans ?_)
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_add du (Tensor.field (area ν) ht hT bel hb mb du),
      Tensor.field_ae (area ν) ht hT bel hb mb du,rep,rep₂] with x a b c d
    rw [a,Pi.add_apply,b,c,d,hm]
    exact (ch.tensor_identity hu hf x (by linarith only [hb x,hT])).symm
  · apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (area ν) (1-m),rep₁] with x a b
    rw [a,b]
    exact mul_comm _ _

#print axioms chart_gradient
#print axioms chart_test
end
end Bolza.Quasi.Surface
