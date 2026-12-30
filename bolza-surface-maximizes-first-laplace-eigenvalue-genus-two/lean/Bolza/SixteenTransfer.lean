import GeoDiskModel

/-! # Pullback of a test function on an embedded disk

For a genus-two surface with probability area, the density in the
Poincaré disk is 1/(π(1−|z|²)²). The area law for measurable sets
gives a measure-preserving chart on each injective closed subdisk.
A continuous function there extends by zero to an integrable function
on the surface, even when its boundary values are nonzero.
-/
namespace Bolza.Disk
open Real Metric MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000

def den (z : ℂ) : ℝ := 1/(Real.pi*(1-‖z‖^2)^2)
def patch (b : ℝ) := Metric.closedBall (0:ℂ) (Real.sqrt b)

theorem patch_mono {a b : ℝ} (h : a ≤ b) : patch a ⊆ patch b :=
  closedBall_subset_closedBall (Real.sqrt_le_sqrt h)

theorem patch_small {b : ℝ} (h : b < 1) : patch b ⊆ Metric.ball (0:ℂ) 1 :=
  closedBall_subset_ball ((Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by simpa using h))

theorem den_cont : ContinuousOn den (Metric.ball (0:ℂ) 1) := by
  unfold den
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  exact mul_ne_zero pi_pos.ne' (pow_ne_zero _ (sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) hz (by decide : (2:ℕ) ≠ 0))).ne')

theorem den_meas : Measurable (fun z => ENNReal.ofReal (den z)) := by
  unfold den
  fun_prop

variable {X : Type}

def extend (p : ℂ → X) (b : ℝ) (f : ℂ → ℝ) : X → ℝ :=
  (p '' patch b).indicator (fun y => f (Function.invFunOn p (patch b) y))

theorem extend_sq (p : ℂ → X) (b : ℝ) (f : ℂ → ℝ) :
    (fun y => extend p b f y ^ 2) = extend p b (fun z => f z ^ 2) := by
  funext y
  by_cases h : y ∈ p '' patch b <;> simp [extend, h]

theorem extend_one (p : ℂ → X) (b : ℝ) :
    extend p b (fun _ => 1) = (p '' patch b).indicator (fun _ => 1) := rfl

theorem extend_apply {p : ℂ → X} {b : ℝ} (hinj : InjOn p (patch b)) (f : ℂ → ℝ)
    {z : ℂ} (hz : z ∈ patch b) : extend p b f (p z) = f z := by
  rw [extend, indicator_of_mem (mem_image_of_mem _ hz), hinj.leftInvOn_invFunOn hz]

variable [TopologicalSpace X] [MeasurableSpace X]

structure Chart (ν : Measure X) (p : ℂ → X) : Prop where
  cont : ContinuousOn p (ball (0:ℂ) 1)
  meas : Measurable p
  area : ∀ s, MeasurableSet s → s ⊆ ball (0:ℂ) 1 → InjOn p s →
    ν (p '' s) = ∫⁻ z in s, ENNReal.ofReal (den z)

namespace Chart
variable {ν : Measure X} {p : ℂ → X} (h : Chart ν p)
theorem mul (_h : Chart ν p) {b : ℝ} (hlt : b < 1) (f : ℂ → ℝ) {U : X → ℝ} {g : ℂ → ℝ}
    (hu : ∀ z ∈ Metric.ball (0:ℂ) 1, U (p z) = g z) :
    (fun y => extend p b f y * U y) = extend p b (fun z => f z * g z) := by
  funext y
  by_cases hy : y ∈ p '' patch b
  · have hk := hu _ (patch_small hlt (Function.invFunOn_mem hy))
    rw [Function.invFunOn_eq hy] at hk
    simp [extend, hy, hk]
  · simp [extend, hy]

include h

theorem preserve {b : ℝ} (hlt : b < 1) (hinj : InjOn p (patch b)) :
    MeasurePreserving p
      ((volume.restrict (patch b)).withDensity (fun z => ENNReal.ofReal (den z)))
      (ν.restrict (p '' patch b)) := by
  refine ⟨h.meas,?_⟩
  ext s hs
  have ht := h.meas hs
  have eq : p '' (p ⁻¹' s ∩ patch b) = s ∩ (p '' patch b) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,hp⟩,rfl⟩
      exact ⟨hz,z,hp,rfl⟩
    · rintro ⟨hy,z,hp,rfl⟩
      exact ⟨z,⟨hy,hp⟩,rfl⟩
  rw [Measure.map_apply h.meas hs, withDensity_apply _ ht, Measure.restrict_restrict ht,
    Measure.restrict_apply hs, ← eq, h.area (p ⁻¹' s ∩ patch b) (ht.inter measurableSet_closedBall)
      (inter_subset_right.trans (patch_small hlt)) (hinj.mono inter_subset_right)]

variable [T2Space X]

theorem inverse_cont {b : ℝ} (hlt : b < 1) (hinj : InjOn p (patch b)) :
    ContinuousOn (Function.invFunOn p (patch b)) (p '' patch b) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  have c : IsCompact (patch b ∩ t) := (isCompact_closedBall _ _).inter_right ht
  refine ⟨p '' (patch b ∩ t),
    (c.image_of_continuousOn (h.cont.mono (inter_subset_left.trans (patch_small hlt)))).isClosed,?_⟩
  ext y
  constructor
  · rintro ⟨hy,⟨z,hz,rfl⟩⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hz] at hy
    exact ⟨⟨z,⟨hz,hy⟩,rfl⟩,z,hz,rfl⟩
  · rintro ⟨⟨z,⟨hz,htz⟩,rfl⟩,hy⟩
    exact ⟨by rw [mem_preimage,hinj.leftInvOn_invFunOn hz]; exact htz,hy⟩

variable [BorelSpace X]

theorem integral {b : ℝ} {f : ℂ → ℝ} (_hb : 0 ≤ b) (hlt : b < 1)
    (hinj : InjOn p (patch b)) (hf : ContinuousOn f (Metric.ball 0 1)) :
    Integrable (extend p b f) ν ∧
      (∫ y, extend p b f y ∂ν) = ∫ z in patch b, den z * f z := by
  have hp := h.preserve hlt hinj
  have hs := patch_small hlt
  have hc : IsCompact (patch b) := isCompact_closedBall _ _
  have hm := (hc.image_of_continuousOn (h.cont.mono hs)).isClosed.measurableSet
  let g := fun y => f (Function.invFunOn p (patch b) y)
  have hg : ContinuousOn g (p '' patch b) :=
    hf.comp (h.inverse_cont hlt hinj) (fun _ hy => hs (Function.invFunOn_mem hy))
  have hm' : AEStronglyMeasurable g
      (Measure.map p ((volume.restrict (patch b)).withDensity (fun z => ENNReal.ofReal (den z)))) :=
    hp.map_eq.symm ▸ hg.aestronglyMeasurable hm
  have eq : EqOn (fun z => (ENNReal.ofReal (den z)).toReal • g (p z))
      (fun z => den z * f z) (patch b) := by
    intro z hz
    simp only [g, hinj.leftInvOn_invFunOn hz, smul_eq_mul,
      ENNReal.toReal_ofReal (show 0 ≤ den z by unfold den; positivity)]
  change Integrable ((p '' patch b).indicator g) ν ∧
    (∫ y, (p '' patch b).indicator g y ∂ν) = _
  rw [integrable_indicator_iff hm, integral_indicator hm, IntegrableOn, ← hp.map_eq,
    integrable_map_measure hm' h.meas.aemeasurable,
    integrable_withDensity_iff_integrable_smul' den_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_map h.meas.aemeasurable hm',
    integral_withDensity_eq_integral_toReal_smul den_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact ⟨(integrableOn_congr_fun eq measurableSet_closedBall).mpr
    (ContinuousOn.integrableOn_compact hc ((den_cont.mul hf).mono hs)),
    setIntegral_congr_fun measurableSet_closedBall eq⟩

#print axioms mul
#print axioms integral
end Chart
end
end Bolza.Disk
