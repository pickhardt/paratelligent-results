import SixteenSheets
import Mathlib.Topology.PartialHomeomorph

/-! # Normalizing the metric at the center of a disk

At the origin of the curvature −1 disk the line element is twice the
Euclidean line element. Multiplying the lifted disk coordinate by two
puts its differential in an orthonormal frame. The surface chart in
that frame is the original chart evaluated at half the increment. -/
namespace Bolza.Tube
open Topology
noncomputable section
set_option maxHeartbeats 1300000

def recenter (D : ℂ → ℂ) (w z : ℂ) : ℂ := (2:ℂ) * D (w+z)

theorem recenter_metric {K : ℝ} {D : ℂ → ℂ} {w : ℂ}
    (h : ContDiffAt ℝ 1 D w) (hz : D w = 0)
    (hm : ∀ v : ℂ, 4 * ‖fderiv ℝ D w v‖^2 =
      (1-‖D w‖^2)^2 * (K^2*v.re^2 + R^2*v.im^2)) :
    recenter D w 0 = 0 ∧ ContDiffAt ℝ 1 (recenter D w) 0 ∧
    ∀ v : ℂ, ‖fderiv ℝ (recenter D w) 0 v‖^2 = K^2*v.re^2 + R^2*v.im^2 := by
  have h₀ : ContDiffAt ℝ 1 D ((fun z : ℂ => w+z) 0) := by simpa using h
  have h₁ : ContDiffAt ℝ 1 (fun z : ℂ => w+z) 0 := contDiffAt_const.add contDiffAt_id
  refine ⟨by simp [recenter, hz], contDiffAt_const.mul (h₀.comp 0 h₁), ?_⟩
  have d : HasFDerivAt D (fderiv ℝ D w) ((fun z : ℂ => w+z) 0) := by
    simpa using (h.differentiableAt le_rfl).hasFDerivAt
  have t : HasFDerivAt (fun z : ℂ => w+z) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)).const_add w
  have j : HasFDerivAt (recenter D w)
      ((2:ℂ) • (fderiv ℝ D w).comp (ContinuousLinearMap.id ℝ ℂ)) 0 :=
    (d.comp 0 t).const_mul _
  intro v
  rw [j.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have m := hm v
  norm_num [hz] at m ⊢
  exact m

theorem half_chart {X : Type} [TopologicalSpace X] {p : ℂ → X}
    (h : ∃ e : PartialHomeomorph ℂ X, 0 ∈ e.source ∧ ⇑e = p) :
    ∃ U ∈ 𝓝 (0:ℂ), IsOpenEmbedding (U.restrict (fun z : ℂ => p (z/2))) := by
  obtain ⟨e,h₀,rfl⟩ := h
  let u := Homeomorph.mulRight₀ ((2:ℂ)⁻¹) (by norm_num)
  let f := u.transPartialHomeomorph e
  have hf : (0:ℂ) ∈ f.source := by
    change u 0 ∈ e.source
    simpa [u] using h₀
  refine ⟨f.source, f.open_source.mem_nhds hf, ?_⟩
  simp only [div_eq_mul_inv]
  exact f.isOpenEmbedding_restrict

#print axioms recenter_metric
#print axioms half_chart
end
end Bolza.Tube
