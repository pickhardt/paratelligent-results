import PeriodSymProducts
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Pi.Bounds

/-! The trace is the integral of the square of the sum of the two
one-form mass densities. Completing the square pointwise gives the
Cauchy bound for the ordinary area normalization. -/
namespace Bolza.PeriodSym
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1100000

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The densities are relative to hyperbolic area. The last three
fields express the product norms in that same normalization. -/
structure Mass (p : Products W) where
  X : Type
  [mx : MeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  area : μ.real Set.univ = 4*Real.pi
  f : X → ℝ
  g : X → ℝ
  hf : Integrable f μ
  hg : Integrable g μ
  hf₂ : Integrable (fun t => f t ^ 2) μ
  hfg : Integrable (fun t => f t * g t) μ
  hg₂ : Integrable (fun t => g t ^ 2) μ
  unitF : (∫ t, f t ∂μ) = 1
  unitG : (∫ t, g t ∂μ) = 1
  xx : (∫ t, f t ^ 2 ∂μ) = ‖p.x‖^2
  xy : (∫ t, f t * g t ∂μ) = ‖p.y‖^2
  yy : (∫ t, g t ^ 2 ∂μ) = ‖p.z‖^2

namespace Mass
variable {p : Products W} (a : Mass p)
attribute [local instance] Mass.mx Mass.finite

private theorem square (u v : ℝ) : (u+v)^2 = u^2 + 2*(u*v) + v^2 := by ring

theorem integral : (∫ t, (a.f t+a.g t)^2 ∂a.μ) = p.trace := by
  simp only [square]
  rw [integral_add (a.hf₂.add'' (a.hfg.const_mul 2)) a.hg₂,
      integral_add a.hf₂ (a.hfg.const_mul 2),integral_const_mul,a.xx,a.xy,a.yy]
  rfl

include a in
theorem lower : 1 ≤ Real.pi * p.trace := by
  have m : Integrable (fun t => (a.f t+a.g t)^2) a.μ := by
    simp only [square]
    exact (a.hf₂.add'' (a.hfg.const_mul 2)).add a.hg₂
  have h : (∫ t, (4*Real.pi)*(a.f t + a.g t) ∂a.μ) ≤
      ∫ t, (4*Real.pi^2)*(a.f t + a.g t)^2 + 1 ∂a.μ := by
    apply integral_mono ((a.hf.add'' a.hg).const_mul _) ((m.const_mul _).add'' (integrable_const _))
    intro t
    dsimp only
    linarith only [sq_nonneg (2*Real.pi*(a.f t+a.g t)-1)]
  rw [integral_const_mul,integral_add a.hf a.hg,a.unitF,a.unitG,
      integral_add (m.const_mul (4*Real.pi^2)) (integrable_const 1),integral_const_mul,
      integral_const,smul_eq_mul,a.area,a.integral] at h
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [h]

include a in
theorem traceBound : 1 ≤ 3.1416*p.trace := by
  have h : 0 ≤ p.trace := by unfold Products.trace; positivity
  exact a.lower.trans (mul_le_mul_of_nonneg_right Real.pi_lt_d4.le h)

#print axioms integral
#print axioms lower
#print axioms traceBound
end Mass
end
end Bolza.PeriodSym
