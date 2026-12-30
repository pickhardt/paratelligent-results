import SixteenTube
import SixteenResidual

/-! # Dirichlet energy of the sheet sum

Pointwise, the squared length of the sum of the gradients is the
sum of their scalar products with that same total gradient. This
keeps all cross terms when the cylinder overlaps itself. We unfold
those scalar products, integrate by parts and fold the result back.
-/
namespace Bolza.Tube.Cylinder
open Set MeasureTheory Real
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {d ℓ ξ : ℝ}
  (c : Cylinder ν d ℓ) (e : Eigenmode ξ)

theorem square_integrable : Integrable (fun y => (c.F e y)^2) ν := by
  have j := (c.smooth.cont c.paths (c.regular e)).1
  have h := (c.area (fun y t _ => e.profile t * push c.l e.profile y)
    ((e.profile_C1.continuous.comp cont_last).mul j)).1
  rw [trace_square] at h
  exact h

def residual := traceSheets c.l (fun y t _ => (e.profile t - e.a) * c.F e y)

theorem residual_eq (y : X) :
    c.residual e y = (c.F e y - (c.l y).length * e.a) * c.F e y :=
  trace_factor c.l e.profile (c.F e) e.a y

theorem energy :
    Integrable (c.residual e) ν ∧
    (∫ y, ‖c.G e y‖^2 ∂ν) = ξ * ∫ y, c.residual e y ∂ν := by
  obtain ⟨j,k⟩ := c.smooth.cont c.paths (c.regular e)
  have m := c.area (fun y t _ => (e.profile t - e.a) * c.F e y)
    (((e.profile_C1.continuous.comp cont_last).sub continuous_const).mul j)
  have dc := (contDiff_one_iff_deriv.mp e.profile_C1).2
  have b := c.area (fun y t v => (deriv e.profile t / R) * ⟪v, c.G e y⟫_ℝ)
    (((dc.comp cont_last).div_const R).mul k)
  refine ⟨m.1, ?_⟩
  have he : (fun y => ‖c.G e y‖^2) =
      traceSheets c.l (fun y t v => (deriv e.profile t / R) * ⟪v, c.G e y⟫_ℝ) :=
    funext fun y => (trace_gradient c.l e.profile y).symm
  unfold residual
  rw [he, b.2, m.2]
  simp only [c.along e, integral_const_mul]
  ring

theorem energy_le :
    (∫ y, ‖c.G e y‖^2 ∂ν) ≤
      ξ * ((∫ y, (c.F e y)^2 ∂ν) - e.a * ∫ y, c.F e y ∂ν) := by
  obtain ⟨i,k⟩ := c.energy e
  have i₂ := c.square_integrable e
  have i₁ := (c.mass e).1.const_mul e.a
  rw [k, ← integral_const_mul e.a, ← integral_sub i₂ i₁]
  refine mul_le_mul_of_nonneg_left (integral_mono i (i₂.sub i₁) ?_) e.pos.le
  exact trace_le c.l e.profile e.profile_nonneg e.a e.a_pos

end
end Bolza.Tube.Cylinder
