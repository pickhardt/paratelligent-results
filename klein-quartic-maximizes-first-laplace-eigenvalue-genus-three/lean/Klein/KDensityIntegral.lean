import KDensitySamples
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Realization of the bounded comparison rule by a finite measure
and arbitrary polar coordinates. For a bounded function that need not be
measurable, take the infimum over its integrable majorants. On every
integrable pullback this is the usual integral. -/
namespace Klein.KDensity
open MeasureTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (z : X → Point)

def majorants (f : Point → ℝ) : Set ℝ :=
  {b | ∃ g : X → ℝ, Integrable g μ ∧ (∀ x, f (z x) ≤ g x) ∧ (∫ x, g x ∂μ) = b}

theorem upper_agrees (f : Point → ℝ) (hf : Integrable (fun x => f (z x)) μ) :
    sInf (majorants μ z f) = ∫ x, f (z x) ∂μ := by
  have h : IsLeast (majorants μ z f) (∫ x, f (z x) ∂μ) := by
    refine ⟨⟨_,hf,fun _ => le_rfl,rfl⟩,?_⟩
    rintro _ ⟨g,hg,hle,rfl⟩
    exact integral_mono hf hg hle
  exact h.csInf_eq

def samples : Samples (μ.real Set.univ) where
  eval := fun f => sInf (majorants μ z f)
  mono := by
    intro f g bf bg h
    obtain ⟨a,_,h₁⟩ := bf
    obtain ⟨_,b,h₂⟩ := bg
    have lower : BddBelow (majorants μ z f) := by
      refine ⟨∫ _ : X, a ∂μ,?_⟩
      rintro _ ⟨u,hu,up,rfl⟩
      exact integral_mono (integrable_const a) hu (fun x => (h₁ _).1.trans (up x))
    have upper : (majorants μ z g).Nonempty :=
      ⟨_,fun _ => b,integrable_const _,fun _ => (h₂ _).2,rfl⟩
    apply le_csInf upper
    rintro _ ⟨u,hu,up,rfl⟩
    exact csInf_le lower ⟨u,hu,fun x => (h _).trans (up x),rfl⟩
  constant := by
    intro b
    rw [upper_agrees μ z _ (integrable_const b)]
    rw [integral_const,smul_eq_mul,mul_comm]

theorem samples_eval (f : Point → ℝ) (hf : Integrable (fun x => f (z x)) μ) :
    (samples μ z).eval f = ∫ x, f (z x) ∂μ :=
  upper_agrees μ z f hf

#print axioms samples
#print axioms samples_eval
end
end Klein.KDensity
