import IGreenSpectral

/-! # A uniform spectral bound would bound the Dirichlet form

Expand a C² function and its Laplacian in the same full basis. The
constant term of the Laplacian is zero. For every other coefficient,
Green's formula transfers the Laplacian to the basis vector.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {p : X → ℂ → X}

theorem Resolution.energy_le (s : Resolution μ p) {B : ℝ} (bound : ∀ i, s.lam i ≤ B)
    {f : X → ℝ} (hf : C2 p f) :
    (∫ x, ‖grad p f x‖^2 ∂μ) ≤ B * ∫ x, (f x)^2 ∂μ := by
  let d := s.integration μ
  have bound' (i : ℕ) : withZero s.lam i ≤ B := by
    cases i with
    | zero => exact (d.nonneg 0).trans (bound 0)
    | succ j => exact bound j
  have w := s.calculus.weak (ν := μ) hf
  obtain ⟨cf,_,cl⟩ := s.calculus.intrinsic _ hf
  let F := (ltwo (μ := μ) cf).toLp f
  let H := (ltwo (μ := μ) cl).toLp (lap p f)
  have ef : (F : X → ℝ) =ᵐ[μ] f := (ltwo cf).coeFn_toLp
  have eh : (H : X → ℝ) =ᵐ[μ] lap p f := (ltwo cl).coeFn_toLp
  have e : ⟪F,H⟫_ℝ ≤ B * ⟪F,F⟫_ℝ := by
    apply hasSum_le _ ((s.b.complete H).mapL (innerSL ℝ F))
      (((s.b.complete F).mapL (innerSL ℝ F)).mul_left B)
    intro i
    simp only [Function.comp_apply,innerSL_apply,real_inner_smul_right]
    rw [d.coefficient w ef eh,real_inner_comm F (s.b.fn i),mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound' i) (mul_self_nonneg _)
  rw [Integration.pairing ef eh,Integration.pairing ef ef,
    (w.green _ _ hf.cOne).2.2] at e
  simpa only [real_inner_self_eq_norm_sq,sq] using e

#print axioms Resolution.energy_le
end
end Bolza.Quasi.Surface
