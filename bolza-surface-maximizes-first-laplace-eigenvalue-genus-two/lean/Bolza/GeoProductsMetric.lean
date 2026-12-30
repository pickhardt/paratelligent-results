import GeoProductsMonic

/-! The metric is ρ |du|², with u the affine coordinate on the base
of the double cover. A lift of a Möbius map preserves its area measure
and its length element. These two properties suffice to make the
quadratic pullbacks unitary. -/
namespace Bolza.GeoProducts
open MeasureTheory PeriodSym.Curve
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 850000
variable {X Q : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

structure Lift (μ : Measure X) (u : X → ℂ) (ρ : X → ℝ) (f : ℂ → ℂ) where
  move : X ≃ᵐ X
  preserves : MeasurePreserving move μ μ
  covers : ∀ᵐ x ∂μ, u (move x) = f (u x)
  length : ∀ᵐ x ∂μ, ρ x = ‖deriv f (u x)‖ ^ 2 * ρ (move x)

structure Model (μ : Measure X) (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  u : X → ℂ
  ρ : X → ℝ
  positive : ∀ᵐ x ∂μ, 0 < ρ x
  regular : ∀ᵐ x ∂μ, P (u x) ≠ 0
  c : Pencil Q
  metric : ∀ q r, ⟪q,r⟫_ℂ =
    ∫ x, conj (c.eval (u x) q / ρ x) * (c.eval (u x) r / ρ x) ∂μ
  rot : Lift μ u ρ spin
  invol : Lift μ u ρ swap

namespace Model
variable (a : Model μ Q)

def value (q : Q) (x : X) := a.c.eval (a.u x) q / a.ρ x

theorem norm (q : Q) : (∫ x, ‖a.value q x‖^2 ∂μ) = ‖q‖^2 := l2 (a.metric q q)

theorem integrable (q : Q) : Integrable (fun x => ‖a.value q x‖^2) μ := by
  apply square_integrable (a.norm q)
  rintro rfl
  filter_upwards with x
  simp [value]

theorem separate (q r : Q) (h : ∀ z, P z ≠ 0 → a.c.eval z q = a.c.eval z r) : q = r := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← a.norm]
  rw [← integral_zero X ℝ (μ := μ)]
  apply integral_congr_ae
  filter_upwards [a.regular] with x hx
  simp [value,h _ hx]

def isometry {f : ℂ → ℂ} (s : Lift μ a.u a.ρ f) (T : Q →ₗ[ℂ] Q)
    (pull : ∀ q z, P z ≠ 0 → a.c.eval z (T q) = deriv f z ^ 2 * a.c.eval (f z) q) :
    Q →ₗᵢ[ℂ] Q where
  toLinearMap := T
  norm_map' := by
    intro q
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← a.norm,← a.norm,← s.preserves.integral_comp' (fun x => ‖a.value q x‖^2)]
    apply integral_congr_ae
    filter_upwards [a.regular,a.positive,s.covers,s.length] with x h p g b
    have hn : ‖deriv f (a.u x)‖^2 ≠ 0 := by
      intro e
      rw [e,zero_mul] at b
      exact p.ne b.symm
    simp only [value,pull _ _ h,g,norm_div,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,b,abs_mul,abs_norm,mul_div_mul_left _ _ hn]

def chart (A : ℂ) : Chart Q where
  x := a.c.form A 0 0
  y := a.c.form 0 A 0
  z := a.c.form 0 0 A
  A := A
  eval := a.c.eval
  separate := a.separate
  ex := fun u _ => by rw [a.c.value]; ring
  ey := fun u _ => by rw [a.c.value]; ring
  ez := fun u _ => by rw [a.c.value]; ring
  t := a.isometry a.rot a.c.turn a.c.turn_eval
  m := a.isometry a.invol a.c.mix a.c.mix_eval
  pullT := a.c.turn_eval
  pullM := a.c.mix_eval

#print axioms chart
end Model
end
end Bolza.GeoProducts
