import RSeam

/-! A centered disk cannot lie in the zero locus of a continuous
function which is nonzero almost everywhere. The atlas controls
integrals of continuous tests, even though a choice of tile at a cut
need not be continuous or measurable. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Filter Topology
open _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}

open Real
namespace Disks

def patchMass (r : ℝ) := ∫ t in (0:ℝ)..r, volumeFactor t * (2*π)

theorem patchMass_pos {r : ℝ} (hr : 0 < r) (u : r ≤ 0.753) : 0 < patchMass r := by
  have ne (t : ℝ) (ht : t ∈ Set.Icc 0 r) : 0 < 1 - t^2 := by
    nlinarith only [ht.1,ht.2,u]
  apply intervalIntegral.integral_pos hr
  · exact ((continuous_const.mul continuous_id).continuousOn.div
      ((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (ne t ht).ne')).mul continuousOn_const
  · intro t ht
    have := ht.1
    unfold volumeFactor
    positivity
  · have e := ne r ⟨hr.le,le_rfl⟩
    refine ⟨r,⟨hr.le,le_rfl⟩,?_⟩
    unfold volumeFactor
    positivity

theorem patch_bound (x : S) {r : ℝ} (hr : 0 < r) (u : r ≤ 0.753)
    (h : S → ℝ) (ch : Continuous h) (nh : ∀ y, 0 ≤ h y)
    (one : ∀ z : ℂ, ‖z‖ ≤ r → h (d.pt x z) = 1) :
    patchMass r ≤ ∫ y, h y ∂μ := by
  obtain ⟨ia,ha⟩ := d.polar x h ch nh
  have n : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc (0:ℝ) 0.753))]
      (fun t => volumeFactor t * ringMean (d.pt x) h t) :=
    ae_restrict_of_forall_mem measurableSet_Ioc (by
      intro t ht
      have := ht.1
      exact mul_nonneg (by unfold volumeFactor; positivity)
        (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => nh _)))
  apply le_trans _ ((intervalIntegral.integral_mono_interval le_rfl hr.le u n ia).trans ha)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hr.le]
  intro t ht
  have v (θ : ℝ) : h (d.pt x (circleMap 0 t θ)) = 1 :=
    one _ (by rw [norm_circleMap_zero,abs_of_nonneg ht.1];exact ht.2)
  simp only [ringMean,v,intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero]

variable [OpensMeasurableSpace S] [IsFiniteMeasure μ]

theorem patch_test (x : S) {r : ℝ} (hr : 0 < r) (u : r ≤ 0.753)
    (δ : S → ℝ) (c : Continuous δ) (n : ∀ᵐ y ∂μ, 0 < δ y) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ δ (d.pt x z) ≠ 0 := by
  by_contra! h
  let f := fun k : ℕ => fun y => max 0 (1 - (k:ℝ) * |δ y|)
  have cf (k : ℕ) : Continuous (f k) :=
    continuous_const.max (continuous_const.sub (continuous_const.mul c.abs))
  have l : Tendsto (fun k => ∫ y, f k y ∂μ) atTop (𝓝 0) := by
    have lim : ∀ᵐ y ∂μ, Tendsto (fun k => f k y) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [n] with y hy
      have v := tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hy.ne')
      exact tendsto_const_nhds.congr' ((v.eventually (eventually_ge_atTop (1:ℝ))).mono
        (fun k hk => (max_eq_left (sub_nonpos.mpr hk)).symm))
    have bound (k : ℕ) : ∀ᵐ y ∂μ, ‖f k y‖ ≤ 1 := by
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _ : (0:ℝ) ≤ f k y)]
      exact max_le zero_le_one (sub_le_self _ (by positivity))
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (F := f)
      (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (fun k => (cf k).aestronglyMeasurable)
      (integrable_const _) bound lim
  apply not_le.mpr (patchMass_pos hr u)
  exact ge_of_tendsto l (Eventually.of_forall (fun k =>
    patch_bound (d:=d) x hr u (f k) (cf k) (fun y => le_max_left _ _)
      (by intro z hz;simp [f,h z hz])))

#print axioms patch_test
end Disks
end
end Klein.Stability.Tiles.Triangulation
