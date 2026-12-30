import WStokesForms
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-! # The natural test space on a compact surface

Centered coefficients of a differential can have measurable frame
jumps. Their magnitudes are continuous because the frame changes
have known scale. Compactness then supplies integrability. -/
namespace Bolza.Poincare.Center
open Tube Complex Metric MeasureTheory Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p}

/-- Complex coefficients of C² one-forms on the centered charts. -/
structure Test (c : Tube.Centered p) (F : X → ℂ → ℂ) : Prop where
  smooth : ∀ x, ContDiffAt ℝ 2 (F x) 0
  compatible : Tensor c 1 F
  joint : Measurable (Function.uncurry F)

namespace Test
variable {F : X → ℂ → ℂ} (h : Test c F)

include h in
theorem meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => F x z :=
  Eventually.of_forall fun z => h.joint.comp (measurable_id.prodMk (measurable_const (a:=z)))

omit [MeasurableSpace X] in
theorem magnitude {n : ℕ} (c : Tube.Centered p) (hc : ∀ x, ContinuousAt (F x) 0)
    (tr : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), F x z =
      deriv (transition c x z) z ^ n * F (p x z) 0) :
    Continuous (fun x => ‖F x 0‖) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨e,he,k⟩ := c.op x
  have eq : map (p x) (𝓝 0) = 𝓝 x := by
    have m := e.map_nhds_eq he
    rw [k,c.center] at m
    exact m
  have cg : ContinuousAt gap 0 :=
    continuousAt_const.sub (continuousAt_id.mul continuous_conj.continuousAt)
  change map (fun y => ‖F y 0‖) (𝓝 x) ≤ 𝓝 ‖F x 0‖
  rw [← eq,Filter.map_map]
  have t : Tendsto (fun z => ‖gap z‖^n * ‖F x z‖) (𝓝 0) (𝓝 ‖F x 0‖) := by
    simpa only [show gap 0 = 1 by simp [gap],norm_one,one_pow,one_mul] using
      (cg.norm.pow n).mul (hc x).norm |>.tendsto
  refine t.congr' ?_
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1),tr x] with z hz hz'
  rw [hz',transition,deriv_shift hz,norm_mul,norm_pow,norm_div,unit c x hz,
    ← mul_assoc,← mul_pow,mul_one_div,div_self (norm_ne_zero_iff.mpr (gap_ne
      (show ‖z‖ < 1 by simpa only [mem_ball,dist_zero_right] using hz))),one_pow,one_mul]
  rfl

include h in
theorem measurable_dir (v : ℂ) :
    Measurable (fun x => fderiv ℝ (F x) 0 v) := by
  classical
  let Q (r : ℝ) (x : X) := r • (F x (0 + r⁻¹ • v) - F x 0)
  have hm : ∀ᶠ r in atTop, Measurable (Q r) := by
    have t : Tendsto (fun r : ℝ => (0 + r⁻¹ • v)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [zero_smul,zero_add] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v
    filter_upwards [t.eventually h.meas] with r hr
    exact (hr.sub h.meas.self_of_nhds).const_smul r
  let A (r : ℝ) := if Measurable (Q r) then Q r else fun _ => 0
  have ha (r : ℝ) : Measurable (A r) := by
    unfold A
    split
    · assumption
    · exact measurable_const
  apply measurable_of_tendsto_metrizable' atTop ha
  rw [tendsto_pi_nhds]
  intro x
  refine (((h.smooth x).differentiableAt (by norm_num)).hasFDerivAt.lim_real v).congr' ?_
  filter_upwards [hm] with r hr
  exact congrFun (show Q r = A r from (if_pos hr).symm) x

include h in
theorem transform (x : X) : ∀ᶠ z in 𝓝 (0:ℂ),
    lower (F x) z = lower (F (p x z)) 0 ∧
    adj2 (F x) z = deriv (transition c x z) z ^ 2 * adj2 (F (p x z)) 0 := by
  filter_upwards [h.compatible x,ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z k hz
  exact one_form_transition hz (unit c x hz)
    ((h.smooth (p x z)).differentiableAt (by norm_num)) (by simpa only [pow_one] using k)

include h in
theorem D_meas (k : ℂ) : Measurable (fun x => D k (F x) 0) :=
  ((h.measurable_dir 1).add ((h.measurable_dir I).const_mul k)).mul_const _

variable [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [TopologicalSpace X] [CompactSpace X] in
private theorem mem_bounded {A : X → ℂ} (ha : Measurable A) {m : ℝ}
    (hm : ∀ x, ‖A x‖ ≤ m) : MemLp A 2 μ :=
  MemLp.of_bound ha.aestronglyMeasurable m (Eventually.of_forall hm)

include h in
theorem center_mem : MemLp (fun x => F x 0 / 2) 2 μ := by
  have k : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ),
      F x z = deriv (transition c x z) z ^ 1 * F (p x z) 0 := by
    intro x
    filter_upwards [h.compatible x] with z hz
    have e : transition c x z z = 0 := shift_zero _ _
    simpa only [e] using hz.self_of_nhds
  obtain ⟨m,hm⟩ := (isCompact_range
    (magnitude c (fun x => (h.smooth x).continuousAt) k)).bddAbove
  apply mem_bounded μ (h.meas.self_of_nhds.div_const 2) (m := m / ‖(2:ℂ)‖)
  intro x
  rw [norm_div]
  exact div_le_div_of_nonneg_right (hm (Set.mem_range_self x)) (norm_nonneg _)

include h in
theorem scalar_mem : MemLp (fun x => lower (F x) 0) 2 μ := by
  have u (x : X) : ContinuousAt (lower (F x)) 0 := by
    have g : ContinuousAt gap 0 :=
      continuousAt_const.sub (continuousAt_id.mul continuous_conj.continuousAt)
    exact ((g.mul g).mul continuousAt_const).mul (D_diff I (h.smooth x)).continuousAt
  have k : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), lower (F x) z =
      deriv (transition c x z) z ^ 0 * lower (F (p x z)) 0 := by
    intro x
    filter_upwards [h.transform x] with z hz
    rw [pow_zero,one_mul]
    exact hz.1
  obtain ⟨m,hm⟩ := (isCompact_range (magnitude c u k)).bddAbove
  exact mem_bounded μ ((h.D_meas I).const_mul (metricInv 0))
    (m := m) fun x => hm (Set.mem_range_self x)

include h in
theorem quad_mem : MemLp (fun x => Lowering.raised (F x)) 2 μ := by
  have u (x : X) : ContinuousAt (adj2 (F x)) 0 := by
    have g : ContinuousAt gap 0 :=
      continuousAt_const.sub (continuousAt_id.mul continuous_conj.continuousAt)
    have a : ContinuousAt connection 0 :=
      (continuousAt_const.mul continuous_conj.continuousAt).mul (g.inv₀ (by simp [gap]))
    exact (a.mul (h.smooth x).continuousAt).sub (D_diff (-I) (h.smooth x)).continuousAt
  obtain ⟨m,hm⟩ := (isCompact_range
    (magnitude c u (n := 2) fun x => (h.transform x).mono fun _ hz => hz.2)).bddAbove
  have hm' : Measurable (fun x => adj2 (F x) 0) :=
    (h.meas.self_of_nhds.const_mul (connection 0)).sub (h.D_meas (-I))
  apply mem_bounded μ (continuous_conj.measurable.comp (hm'.div_const 4)) (m := m / ‖(4:ℂ)‖)
  intro x
  change ‖Lowering.raised (F x)‖ ≤ _
  rw [Lowering.raised,norm_star,norm_div]
  exact div_le_div_of_nonneg_right (hm (Set.mem_range_self x)) (norm_nonneg _)

#print axioms center_mem
#print axioms scalar_mem
#print axioms quad_mem
end Test
end
end Bolza.Poincare.Center
