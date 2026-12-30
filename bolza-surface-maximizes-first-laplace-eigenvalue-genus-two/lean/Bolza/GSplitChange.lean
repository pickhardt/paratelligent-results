import WMarking
import WChange

/-! # Testing the curvature equation on the marked surface

The sign convention for the positive Laplacian gives op = jac · Δᵣ u.
The Green formula is in the target probability measure, so both sides
are multiplied by the area of the surface before changing density.
-/
namespace Bolza.Quasi.Surface.ConformalChange
open MeasureTheory Deformation
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ σ : Measure X} {b : X → ℂ} {p r : X → ℂ → X}
    (g : ConformalChange μ σ b)

theorem weak (a : Change p r b g.u) (new : Calculus σ r) (hu : C2 p g.u)
    (hm : Continuous (fun x => ‖b x‖)) (small : ∀ x, ‖b x‖ ≤ 1)
    (op : ∀ x, g.op x = jac (b x) (g.u x) * lap r g.u x) {f : X → ℝ} (hf : C2 p f) :
    (∫ x, jac (b x) (g.u x) * ⟪grad r g.u x,grad r f x⟫_ℝ ∂μ) =
      ∫ x, (1 - jac (b x) (g.u x)) * f x ∂μ := by
  let d := fun x => jac (b x) (g.u x)
  have nonneg (x : X) : 0 ≤ d x := by
    have le := pow_le_pow_left₀ (norm_nonneg _) (small x) 2
    rw [one_pow] at le
    exact mul_nonneg (sub_nonneg.mpr le) (Real.exp_pos _).le
  have meas : Measurable d := by
    have u := g.continuous
    unfold d jac
    exact Continuous.measurable (by fun_prop)
  have change (F : X → ℝ) : (∫ x, d x * F x ∂μ) =
      (ENNReal.ofReal (4*Real.pi)).toReal • ∫ x, F x ∂σ := by
    have fin : ∀ᵐ x ∂μ, ENNReal.ofReal (d x) < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have e := integral_withDensity_eq_integral_toReal_smul meas.ennreal_ofReal fin F
    rw [show μ.withDensity (fun x => ENNReal.ofReal (d x)) = _ from g.change,
      integral_smul_measure] at e
    simpa only [ENNReal.toReal_ofReal (nonneg _),smul_eq_mul] using e.symm
  obtain ⟨_,_,green⟩ := new.green g.u (a.transfer hu) f _ (a.transfer hf).cOne
  calc
    _ = ∫ x, d x * ⟪grad r f x,grad r g.u x⟫_ℝ ∂μ := by
      exact integral_congr_ae (ae_of_all _ fun x =>
        congrArg (d x * ·) (real_inner_comm (grad r f x) (grad r g.u x)))
    _ = ∫ x, d x * (f x * lap r g.u x) ∂μ := by rw [change,change,green]
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [d]
      rw [← eq_sub_of_add_eq (g.curvature x),op]
      ring

#print axioms weak
end
end Bolza.Quasi.Surface.ConformalChange
