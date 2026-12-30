import EighteenLinear

/-! # A bound uniform in the visible part of the period vector

Keep the contribution of the first variation when estimating the
Rayleigh quotient. The mass enters twice, with opposite signs. -/
namespace Bolza.FirstTrial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

variable {target lam t x c₁ : ℝ} (f : FirstTrial target lam t x c₁)

include f in
theorem upper_slope (hc : 1.991 ≤ c₁) : f.a ≤ -1.1495*x := by
  have ab := f.eigen.1
  have ac := f.eigen.2
  have tr := f.trace
  have ha : f.a ≤ 0 := by linarith
  have id : 6*f.a^2-(f.a^2+f.b^2+f.c^2) = 2*(f.b-f.a)*(f.c-f.a) := by
    linear_combination (3*f.a-f.b-f.c)*tr
  have i : (1.1495*x)^2 ≤ (-f.a)^2 := by
    linarith only [id, f.frobenius hc, sq_nonneg x,
      mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr ac)]
  have h := le_of_sq_le_sq i (neg_nonneg.mpr ha)
  linarith

include f in
theorem directional (ht : 0 ≤ t) (hT : t ≤ 0.04) (hx : 0 ≤ x)
    (hl : 0 ≤ lam) (hu : lam ≤ 3.838889) (hc : 1.991 ≤ c₁) :
    target - lam ≤ 3.357*t^2 - 1.148*x := by
  obtain ⟨l,u⟩ := f.form.comparison ht hT le_rfl (by linarith only [sq_nonneg t])
  have t2 := pow_le_pow_left₀ ht hT 2
  have lo : 0.99954 ≤ f.form.mass := by linarith only [l,t2]
  have pos : 0 < f.form.mass := by linarith only [lo]
  have hi : f.form.mass ≤ 1.0011 := by
    linarith only [u,t2,mul_le_mul_of_nonneg_left t2 pos.le]
  have num := f.numerator hT hl hu l
  unfold strongCost at num
  apply le_of_mul_le_mul_right _ pos
  linarith only [num,f.upper_slope hc,mul_le_mul_of_nonneg_right lo (sq_nonneg t),
    mul_le_mul_of_nonneg_right hi hx,hx,sq_nonneg t]

#print axioms directional
end
end Bolza.FirstTrial
