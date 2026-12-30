import GScale

/-! # Normalizing the four unscaled fields for the mass estimate -/
namespace Bolza.Green
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]

structure Responses (H L : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  u : H
  du : L
  Γ : H
  e : H
  q : H
  dq : L
  quadratic : Scalar e q dq
  grad : Solution H L
  full : Solution H L
  even : Solution H L

namespace Responses
variable {t z w s p : ℝ} (a : Responses H L)

structure Bounds (t z w s p : ℝ) : Prop where
  s₀ : 0 ≤ s
  test : (1-0.535*0.04)/(1+0.535*0.04)*‖a.du‖^2 ≤
    0.535*t^2*‖a.u‖-2*(1-0.287*0.04^2)*‖a.u‖^2
  total : s*(1-0.535*t) ≤ 2*0.535*(1-0.535*t)+2*0.287*t
  linear : p*(1-0.535*t) ≤ 2*0.535*z*(1-0.535*t)+2*0.287
  split : ‖a.e‖ ≤ 2*0.535*z*w*t^3
  aGrad : ‖a.grad.a - a.e‖ ≤ ‖a.Γ‖
  bGrad : ‖a.grad.b‖ ≤ s*t*‖a.du‖
  aFull : ‖a.full.a‖ ≤ ‖a.Γ‖
  bFull : ‖a.full.b‖ ≤ s*t*‖a.du‖
  aEven : ‖a.even.a‖ ≤ ‖a.Γ‖
  bEven : ‖a.even.b‖ ≤ p*t^2*‖a.du‖ + s*t*‖a.grad.df-a.grad.dh‖

variable (ht : 0 < t) (b : a.Bounds t z w s p)

def normalize : System t z w where
  H := H
  L := L
  u := ‖a.u‖/t^2
  g := ‖a.du‖/t^2
  G := ‖a.Γ‖/t^4
  s := s
  plus := p
  g₀ := by positivity
  s₀ := b.s₀
  test := by
    have k := div_le_div_of_nonneg_right b.test (show 0 ≤ t^4 by positivity)
    apply le_of_eq_of_le _ (le_of_le_of_eq k _)
    · rw [div_pow,← mul_div_assoc,← pow_mul]
    · field_simp
      ring
  total := b.total
  linear := b.linear
  eOdd := (t^3)⁻¹ • a.e
  q := (t^3)⁻¹ • a.q
  dq := (t^3)⁻¹ • a.dq
  quadratic := a.quadratic.scale _
  split := by
    rw [div_norm _ (pow_pos ht 3),div_le_iff₀ (pow_pos ht 3)]
    exact b.split
  grad := a.grad.scaled (t^3)
  full := a.full.scaled (t^3)
  even := a.even.scaled (t^4)
  aGrad := by
    change ‖(t^3)⁻¹ • a.grad.a - (t^3)⁻¹ • a.e‖ ≤ _
    rw [← smul_sub,div_norm _ (pow_pos ht 3)]
    apply le_of_le_of_eq (div_le_div_of_nonneg_right b.aGrad (show 0 ≤ t^3 by positivity))
    field_simp
    ring
  bGrad := by
    change ‖(t^3)⁻¹ • a.grad.b‖ ≤ _
    rw [div_norm _ (pow_pos ht 3)]
    apply le_of_le_of_eq (div_le_div_of_nonneg_right b.bGrad (show 0 ≤ t^3 by positivity))
    field_simp
    ring
  aFull := by
    change ‖(t^3)⁻¹ • a.full.a‖ ≤ _
    rw [div_norm _ (pow_pos ht 3)]
    apply le_of_le_of_eq (div_le_div_of_nonneg_right b.aFull (show 0 ≤ t^3 by positivity))
    field_simp
    ring
  bFull := by
    change ‖(t^3)⁻¹ • a.full.b‖ ≤ _
    rw [div_norm _ (pow_pos ht 3)]
    apply le_of_le_of_eq (div_le_div_of_nonneg_right b.bFull (show 0 ≤ t^3 by positivity))
    field_simp
    ring
  aEven := by
    change ‖(t^4)⁻¹ • a.even.a‖ ≤ _
    rw [div_norm _ (pow_pos ht 4)]
    exact div_le_div_of_nonneg_right b.aEven (by positivity)
  bEven := by
    change ‖(t^4)⁻¹ • a.even.b‖ ≤ _
    rw [div_norm _ (pow_pos ht 4),Solution.scaled_grad _ _ (pow_pos ht 3)]
    apply le_of_le_of_eq (div_le_div_of_nonneg_right b.bEven (show 0 ≤ t^4 by positivity))
    field_simp
    ring

theorem norm_m2 : (a.normalize ht b).m2*t^3 = ‖a.e-(2:ℝ) • a.q‖ := by
  change ‖(t^3)⁻¹ • a.e - (2:ℝ) • ((t^3)⁻¹ • a.q)‖ * t^3 = _
  rw [smul_comm (2:ℝ) (t^3)⁻¹,← smul_sub,div_norm _ (pow_pos ht 3),div_mul_cancel₀ _ (by positivity)]

theorem norm_r : (a.normalize ht b).r*t^3 = ‖a.full.residual‖ :=
  a.full.scaled_residual _ (pow_pos ht 3)

theorem norm_even : (a.normalize ht b).rPlus*t^4 = ‖a.even.residual‖ :=
  a.even.scaled_residual _ (pow_pos ht 4)

theorem norm_gamma : (a.normalize ht b).G*t^4 = ‖a.Γ‖ :=
  div_mul_cancel₀ _ (by positivity)

#print axioms normalize
end Responses
end
end Bolza.Green
