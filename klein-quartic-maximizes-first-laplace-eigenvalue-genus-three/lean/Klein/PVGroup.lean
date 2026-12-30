import PVFlow
/-! # Uniform displacement from the group law and pointwise speed
Only the infinitesimal metric speed at time zero is required. -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {f u w : X → ℝ}

structure GradientFlow (μ : Measure X) (f u w : X → ℝ) where
  φ : ℝ → X → X
  c : Continuous (Function.uncurry φ)
  start : ∀ x, φ 0 x = x
  act : ∀ s t x, φ (s+t) x = φ s (φ t x)
  law : ∀ t, Measure.map (φ t) μ = μ.withDensity (fun x => ENNReal.ofReal (density φ f t x))
  speed : ∀ x, Tendsto (fun t => dist x (φ t x) / t) (𝓝[>] (0:ℝ)) (𝓝 (w x))
  chain : ∀ x, HasDerivAt (fun t => u (φ t x)) (w x ^ 2) 0

namespace GradientFlow
variable (v : GradientFlow μ f u w)

omit [BorelSpace X] in
theorem increments (x : X) (t : ℝ) :
    Tendsto (fun z => dist (v.φ t x) (v.φ z x) / (z-t)) (𝓝[>] t) (𝓝 (w (v.φ t x))) := by
  have sub : Tendsto (fun z : ℝ => z-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [id_eq,sub_self] using ((continuous_id.sub continuous_const :
        Continuous (fun z : ℝ => z-t)).tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    · filter_upwards [self_mem_nhdsWithin] with z hz using sub_pos.mpr (show t < z from hz)
  simpa only [Function.comp_def, ← v.act, sub_add_cancel] using (v.speed (v.φ t x)).comp sub

omit [BorelSpace X] in
theorem forward {C : ℝ} (b : ∀ y, w y ≤ C) (x : X) {s t : ℝ} (hst : s ≤ t) :
    dist (v.φ s x) (v.φ t x) ≤ C * dist s t := by
  have d : Continuous (fun z => v.φ z x) :=
    show Continuous ((Function.uncurry v.φ) ∘ (fun z => (z,x))) from
      v.c.comp (continuous_id.prodMk continuous_const)
  rw [dist_comm s,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun z => dist (v.φ s x) (v.φ z x)) (B := fun z => C*(z-s)) (B' := fun _ => C)
    (continuous_const.dist d).continuousOn (by simp)
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn ?_ ?_
    (right_mem_Icc.mpr hst)
  · intro z _
    simpa only [mul_one] using (((hasDerivAt_id' z).sub_const s).const_mul C).hasDerivWithinAt
      (s := Ici z)
  · intro z _ r hr
    apply Eventually.frequently
    filter_upwards [(v.increments x z).eventually (gt_mem_nhds ((b _).trans_lt hr)),
      self_mem_nhdsWithin] with y hy hzy
    rw [slope_def_field]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sub_le_iff_le_add'.mpr (dist_triangle (v.φ s x) (v.φ z x) (v.φ y x)))
      (sub_nonneg.mpr (le_of_lt hzy))) hy

def toFlow [CompactSpace X] (hw : Continuous w) : Flow μ f u w where
  φ := v.φ
  c := v.c
  start := v.start
  speed := v.speed
  chain := v.chain
  law := v.law
  bounded := by
    obtain ⟨B,h⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
    let C := B.toNNReal
    have bound : ∀ y, w y ≤ (C:ℝ) :=
      fun y => (le_abs_self _).trans ((h y (mem_univ _)).trans (Real.le_coe_toNNReal _))
    refine ⟨C,fun x => LipschitzWith.of_dist_le_mul fun s t => ?_⟩
    rcases le_total s t with l|l
    · exact v.forward bound x l
    · rw [dist_comm, dist_comm s]
      exact v.forward bound x l

#print axioms toFlow
end GradientFlow
end
end Klein.Hexagonal.Poisson
