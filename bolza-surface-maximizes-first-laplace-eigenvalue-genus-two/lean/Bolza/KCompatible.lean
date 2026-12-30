import KAtlas

/-! # Recovering the curvature laws from their compatibility equation

The two prescriptions for curvature agree on their common domain.
The Codazzi expression fixes the value there and on all other small
regular Codazzi fields. For the remaining fields that come from a
chart change, uniqueness of the scale gives the conformal expression.
Outside the prescribed domains the extension is arbitrary and carries
no curvature interpretation.
-/
namespace Bolza.Quasi.Surface.Curv
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

theorem compatible {X : Type} [TopologicalSpace X] {p r : X → ℂ → X}
    (a : SmoothCharts p r) (c : Tube.Centered p) (d : Tube.Centered r)
    (law : ∀ {b : X → ℂ} {u : X → ℝ}, (∀ x, ‖b x‖ < 1) →
      FrameRegular c b → Codazzi c b → C2 p u → Change p r b u →
      ∀ x, Deformation.jac (b x) (u x) * (1 + lap r u x) = 1) :
    Nonempty (CurvatureLaws c r) := by
  classical
  refine ⟨⟨fun b x => if Codazzi c b then -1 / (1-‖b x‖^2)
    else Real.exp (2*a.logScale x) * (-1 - lap r a.logScale x),?_,?_⟩⟩
  · intro b small _ h x
    dsimp only
    have nz : 1 - ‖b x‖^2 ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ (norm_nonneg _) (small x) (by decide : 2 ≠ 0)).ne'
    rw [if_pos h,det_bel,div_mul_cancel₀ _ nz]
  · intro b u small reg hu m x
    dsimp only
    split
    next h =>
      have nz : 1 - ‖b x‖^2 ≠ 0 :=
        sub_ne_zero.mpr (pow_lt_one₀ (norm_nonneg _) (small x) (by decide : 2 ≠ 0)).ne'
      rw [div_eq_iff nz]
      have k := law small reg h hu m x
      unfold Deformation.jac at k
      linarith only [k]
    next => rw [log_unique a d m]

#print axioms compatible
end
end Bolza.Quasi.Surface.Curv
