import JCReadout

/-! # Recovering the mixed pairings from the norm identities

The same real Hilbert space represents volume and energy.
Polarization converts the two evaluation isometries to bilinear
identities. A vector in a fixed direction times a scalar test
picks out the corresponding real component of the column. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


variable {S : Type} [MeasurableSpace S] {μ : Measure S}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H}

namespace Evaluation

theorem polarize (F : H → S → ℝ) (L : H →ₗ[ℝ] H)
    (h : ∀ x, Integrable (F x) μ ∧ (∫ z, F x z ∂μ) = ‖L x‖^2)
    (x y : H) (g : S → ℝ)
    (p : ∀ z, F (x+y) z - F x z - F y z = 2*g z) :
    ⟪L x,L y⟫_ℝ = ∫ z, g z ∂μ := by
  have e : (∫ z, F (x+y) z - F x z - F y z ∂μ) = ∫ z, 2*g z ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall p)
  rw [integral_sub ((h (x+y)).1.sub' (h x).1) (h y).1,integral_sub (h (x+y)).1 (h x).1,
    (h _).2,(h _).2,(h _).2,map_add,norm_add_sq_real,integral_const_mul] at e
  linarith only [e]

theorem component (v w : V) (h : ℝ) :
    ‖w + h • v‖^2 = ‖w‖^2 + 2*((⟪v,w⟫_ℂ).re*h) + ‖h • v‖^2 := by
  rw [add_comm w,norm_add_sq (𝕜:=ℂ),← Complex.coe_smul,inner_smul_left,
    Complex.conj_ofReal,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

variable (e : Evaluation μ c) (v : V) (z w : H)

theorem volume_pair {h : S → ℝ} (u : ∀ x, e.val w x = h x • v) :
    ⟪c.u z,c.u w⟫_ℝ = ∫ x, e.realF z v x * h x ∂μ := by
  refine polarize (fun y x => ‖e.val y x‖^2) c.u e.volume z w _ (fun x => ?_)
  simp only [map_add,Pi.add_apply,u,component,realF]
  ring

theorem energy_pair {h : S → ℂ} (a : ∀ x, e.dx w x = (h x).re • v)
    (b : ∀ x, e.dy w x = (h x).im • v) :
    ⟪c.d z,c.d w⟫_ℝ = ∫ x, ⟪e.grad z v x,h x⟫_ℝ ∂μ := by
  refine polarize (fun y x => ‖e.dx y x‖^2 + ‖e.dy y x‖^2) c.d e.energy z w _ (fun x => ?_)
  simp only [map_add,Pi.add_apply,a,b,component,grad,realGrad,real_inner_eq_re_inner (𝕜:=ℂ),
    RCLike.re_to_complex,RCLike.inner_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem global_energy (hz : c.global z) (hw : c.global w) :
    ⟪c.d z,c.d w⟫_ℝ = ⟪c.lap z,c.u w⟫_ℝ := by
  have h : c.global (z+w) :=
    ⟨by rw [map_add,hz.1,hw.1,add_zero],by rw [map_add,hz.2,hw.2,add_zero]⟩
  have g := c.green z w hw.1 hw.2
  rw [hz.1,hz.2,inner_zero_left,inner_zero_left,add_zero,sub_zero] at g
  have d := c.energy h
  rw [map_add,map_add,map_add,norm_add_sq_real,inner_add_right,inner_add_left,
    inner_add_left,real_inner_comm (c.u z) (c.lap w),g,c.energy hz,c.energy hw] at d
  linarith only [d]

#print axioms volume_pair
#print axioms energy_pair
#print axioms global_energy
end Evaluation
end
end Klein.Stability.ComplexTest
