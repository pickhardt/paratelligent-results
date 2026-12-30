import FSStretch
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Local Lipschitz bounds on Hausdorff area and continuous densities. -/
namespace Klein.Hexagonal.Stretch
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

def Within (k a b : ℝ≥0∞) := a ≤ k * b ∧ b ≤ k * a

theorem Within.trans {k l a b c : ℝ≥0∞} (h : Within k a b) (g : Within l b c) :
    Within (k * l) a c := by
  exact ⟨h.1.trans ((mul_le_mul_left' g.1 _).trans_eq (mul_assoc _ _ _).symm),
    g.2.trans ((mul_le_mul_left' h.2 _).trans_eq (by ac_rfl))⟩

theorem Within.scale {k a b : ℝ≥0∞} (h : Within k a b) (c : ℝ≥0∞) :
    Within k (c*a) (c*b) := by
  exact ⟨(mul_le_mul_left' h.1 c).trans_eq (by ac_rfl),
    (mul_le_mul_left' h.2 c).trans_eq (by ac_rfl)⟩

theorem Within.symm {k a b : ℝ≥0∞} (h : Within k a b) : Within k b a := ⟨h.2,h.1⟩

theorem plane :
    ∃ r : ℝ≥0, 0 < (r : ℝ) ∧ (volume : Measure ℂ) = r • (μH[2] : Measure ℂ) := by
  haveI : Measure.IsAddHaarMeasure (μH[2] : Measure ℂ) := by
    simpa [Module.finrank_eq_card_basis Complex.basisOneI] using (inferInstance : Measure.IsAddHaarMeasure (μH[Module.finrank ℝ ℂ] : Measure ℂ))
  exact ⟨_,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem distortion {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} (hr : (volume : Measure ℂ) = r • (μH[2] : Measure ℂ))
    {φ : ℂ → X} (h : Tangent φ) {k : ℝ≥0} (l : 1 < (k : ℝ)) :
    ∃ V ∈ 𝓝 (0:ℂ), ∀ W ⊆ V,
      Within ((k:ℝ≥0∞)^2) (volume W) ((r • μH[2] : Measure X) (φ '' W)) := by
  obtain ⟨V,hV,L,U⟩ := h k l
  refine ⟨V,hV,fun W sub => ?_⟩
  rw [hr,Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply]
  apply Within.scale
  have upper := (L.mono sub).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.rpow_two] at upper
  refine ⟨?_,upper⟩
  have inj : InjOn φ W := by
    intro a ha b hb eq
    apply dist_le_zero.mp
    simpa [eq] using U a (sub ha) b (sub hb)
  let f := Function.invFunOn φ W
  have lift : ∀ a ∈ W, f (φ a) = a := fun a ha => inj.leftInvOn_invFunOn ha
  have lip : LipschitzOnWith k f (φ '' W) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [lift a ha,lift b hb]
    exact U a (sub ha) b (sub hb)
  have A := lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2)
  rw [ENNReal.rpow_two] at A
  refine le_trans (measure_mono ?_) A
  exact fun a ha => ⟨φ a,mem_image_of_mem _ ha,lift a ha⟩

theorem density {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] (ν : Measure Y)
    {a : Y → ℝ} {x : Y} (c : ContinuousAt a x) (p : 0 < a x)
    {k : ℝ≥0} (l : 1 < (k : ℝ)) :
    ∃ V ∈ 𝓝 x, ∀ W ⊆ V, MeasurableSet W →
      Within (k:ℝ≥0∞) (∫⁻ y in W, ENNReal.ofReal (a y) ∂ν) (ENNReal.ofReal (a x) * ν W) := by
  have pos : a x < k * a x := lt_mul_of_one_lt_left p l
  have H : ∀ᶠ y in 𝓝 x, a y < k * a x ∧ a x < k * a y :=
    (c.eventually (gt_mem_nhds pos)).and ((continuousAt_const.mul c).eventually (lt_mem_nhds pos))
  refine ⟨_,H,fun W sub hW => ?_⟩
  have U : ∀ y ∈ W, ENNReal.ofReal (a y) ≤ (k:ℝ≥0∞) * ENNReal.ofReal (a x) ∧
      ENNReal.ofReal (a x) ≤ (k:ℝ≥0∞) * ENNReal.ofReal (a y) := by
    intro y hy
    have t := sub hy
    simpa only [ENNReal.ofReal_mul k.coe_nonneg,ENNReal.ofReal_coe_nnreal] using
      And.intro (ENNReal.ofReal_le_ofReal t.1.le) (ENNReal.ofReal_le_ofReal t.2.le)
  constructor
  · rw [← mul_assoc,← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hW (fun y hy => (U y hy).1))
  · rw [← setLIntegral_const,← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hW (fun y hy => (U y hy).2))

#print axioms distortion
#print axioms density
end
end Klein.Hexagonal.Stretch
