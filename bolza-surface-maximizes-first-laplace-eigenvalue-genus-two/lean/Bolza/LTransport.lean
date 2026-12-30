import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-! # Probability area and metric area on a single chart

Only the exact pullback of probability area is used. All estimates
on the fields use metric area, whose total mass is 4π.
-/
namespace Bolza.WeakRank
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

def vol {X : Type} [MeasurableSpace X] (ν : Measure X) : Measure X :=
  ENNReal.ofReal (4 * Real.pi) • ν

def patch := closedBall (0:ℂ) (Real.sqrt 0.41)
def density (z : ℂ) := 4 / (1-‖z‖^2)^2
def probability (z : ℂ) := ENNReal.ofReal (1/(Real.pi*(1-‖z‖^2)^2))

theorem measurable_patch : MeasurableSet patch := measurableSet_closedBall

theorem in_patch {z : ℂ} : z ∈ patch ↔ ‖z‖^2 ≤ 0.41 := by
  rw [patch,mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (by norm_num)]

theorem density_pos {z : ℂ} (hz : z ∈ patch) : 0 < density z := by
  have a : 0 < 1-‖z‖^2 := by linarith [in_patch.mp hz]
  unfold density
  positivity

theorem density_eq (z : ℂ) :
    density z = (4 * Real.pi) * (probability z).toReal := by
  rw [probability, ENNReal.toReal_ofReal (by positivity), density,
    ← mul_div_assoc, mul_one, ← div_div, mul_div_cancel_right₀ _ Real.pi_pos.ne']

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    {p : ℂ → X} {S : Set X}

def ReadsArea (ν : Measure X) (p : ℂ → X) (S : Set X) :=
  MeasurePreserving p ((volume.restrict patch).withDensity probability) (ν.restrict S)

theorem read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : ReadsArea ν p S) {f : X → E} (hf : Integrable f (vol ν)) :
    Integrable (patch.indicator (fun z => density z • f (p z))) ∧
    (∫ z, patch.indicator (fun z => density z • f (p z)) z) =
      ∫ y in S, f y ∂vol ν := by
  have hm : Measurable probability := by unfold probability; fun_prop
  have fin : ∀ᵐ z ∂volume.restrict patch, probability z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hr : Integrable f ν :=
    (integrable_smul_measure (by positivity : ENNReal.ofReal (4*Real.pi) ≠ 0)
      ENNReal.ofReal_ne_top).mp hf
  have m : MeasurePreserving p ((volume.restrict patch).withDensity probability)
      (ν.restrict S) := hp
  have r : Integrable f (Measure.map p ((volume.restrict patch).withDensity probability)) := by
    rw [m.map_eq]; exact hr.restrict
  have i : IntegrableOn (fun z => (probability z).toReal • f (p z)) patch := by
    rw [IntegrableOn, ← integrable_withDensity_iff_integrable_smul' hm fin]
    exact (integrable_map_measure r.aestronglyMeasurable m.measurable.aemeasurable).mp r
  have e : (∫ z in patch, (probability z).toReal • f (p z)) = ∫ y in S, f y ∂ν := by
    rw [← integral_withDensity_eq_integral_toReal_smul hm fin,← m.map_eq,
      integral_map m.measurable.aemeasurable r.aestronglyMeasurable]
  simp only [density_eq,mul_smul (4*Real.pi)]
  rw [integrable_indicator_iff measurable_patch,integral_indicator measurable_patch,
    integral_smul,e,vol,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  exact ⟨i.integrable.smul (4*Real.pi),rfl⟩

def energy (p : ℂ → X) (u : X → ℂ) : ℂ → ℝ :=
  patch.indicator fun z => density z * ‖u (p z)‖^2

theorem estimate (hp : ReadsArea ν p S) (u : Lp ℂ 2 (vol ν)) :
    Integrable (energy p u) ∧ (∫ z, energy p u z) ≤ ‖u‖^2 := by
  have sq : Integrable (fun x => ‖u x‖^2) (vol ν) := (Lp.memLp u).norm.integrable_sq
  obtain ⟨i,e⟩ := read hp sq
  have v : (∫ x, ‖u x‖^2 ∂vol ν) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  exact ⟨i,e.trans_le ((setIntegral_le_integral sq (Eventually.of_forall fun _ =>
    sq_nonneg _)).trans_eq v)⟩

#print axioms read
#print axioms estimate
end
end Bolza.WeakRank
