import HNormal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Averaging a normal derivative over the two sides of a geodesic
The parameter interval has unit measure, half for each side. The angle
can have a seam. Only differentiability along individual normal lines
is needed, together with a uniform bound on the radial derivative. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Fermi
abbrev radial := MeasureTheory.volume.restrict (Ioc (0:ℝ) R)
abbrev angular := MeasureTheory.volume.restrict (Ioc (0:ℝ) 1)

theorem mass (z : ℝ) : (∫ _ : ℝ, z ∂angular) = z := by
  rw [angular,setIntegral_const,volume_real_Ioc]
  norm_num

structure Control {Y : Type} [MeasurableSpace Y] (f : Y → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ B, ∀ p, ‖f p‖ ≤ B

namespace Control
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {f g : Y → ℝ}

theorem integrable (h : Control f) (μ : Measure Y) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨B,b⟩ := h.bound
  exact (integrable_const B).mono' h.meas.aestronglyMeasurable (Eventually.of_forall b)

theorem comp (h : Control f) {q : Z → Y} (m : Measurable q) : Control (f ∘ q) := by
  obtain ⟨B,b⟩ := h.bound
  exact ⟨h.meas.comp m,B,fun z => b (q z)⟩

theorem mul (h : Control f) (j : Control g) : Control (fun p => f p * g p) := by
  obtain ⟨B,b⟩ := h.bound
  obtain ⟨C,c⟩ := j.bound
  refine ⟨h.meas.mul j.meas,B*C,fun p => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (b p) (c p) (norm_nonneg _) ((norm_nonneg _).trans (b p))

theorem add (h : Control f) (j : Control g) : Control (fun p => f p + g p) := by
  obtain ⟨B,b⟩ := h.bound
  obtain ⟨C,c⟩ := j.bound
  exact ⟨h.meas.add j.meas,B+C,fun p => (norm_add_le _ _).trans (add_le_add (b p) (c p))⟩

theorem cut (h : Control f) {s : Set Y} (m : MeasurableSet s) : Control (s.indicator f) := by
  obtain ⟨B,b⟩ := h.bound
  exact ⟨h.meas.indicator m,B,fun p => (norm_indicator_le_norm_self _ _).trans (b p)⟩

end Control

def average (F : ℝ × ℝ → ℝ) (r : ℝ) := ∫ t, F (r,t) ∂angular

theorem average_cont {F : ℝ × ℝ → ℝ} (h : Control F)
    (c : ∀ t, Continuous (fun r => F (r,t))) : Continuous (average F) := by
  obtain ⟨B,b⟩ := h.bound
  exact continuous_of_dominated (μ:=angular)
    (F:=fun r t => F (r,t)) (fun _ => (h.meas.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun r => Eventually.of_forall (fun t => b (r,t))) (integrable_const B)
    (Eventually.of_forall c)

theorem average_diff {F D : ℝ × ℝ → ℝ} (h : Control F) (k : Control D)
    (d : ∀ r t, HasDerivAt (fun s => F (s,t)) (D (r,t)) r) (r : ℝ) :
    HasDerivAt (average F) (average D r) r := by
  obtain ⟨B,b⟩ := k.bound
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun r t => F (r,t))
    (F':=fun r t => D (r,t)) (μ:=angular) (x₀:=r) (ε:=1) one_pos
    (Eventually.of_forall fun _ => (h.meas.comp measurable_prodMk_left).aestronglyMeasurable)
    ((h.comp measurable_prodMk_left).integrable _)
    (k.meas.comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun t s _ => b (s,t)) (integrable_const B)
    (Eventually.of_forall fun t s _ => d s t)).2

end Fermi
end
end Klein.Sys
