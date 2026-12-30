import FourteenRescale
import FourteenBracketBase

/-! With x = t² X and y = t⁵ Y, the forms dX/Y and X dX/Y on the
normalized model pull back to t³ u and t w on the original model.
The accessory parameters have weights 2, 4 and 6. The quadratic and
quartic bracket polynomials are invariant under this change of basis. -/
namespace Bolza.Quintic
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

def normalized (p : Quintic) (t : ℂ) : Quintic :=
  p.scaled (t^2) (p.σ/t^2) (p.τ/t^4) (p.υ/t^6)

theorem normalized_third (p : Quintic) {t : ℂ} (ht : t ≠ 0) (u w : ℂ) :
    let q := p.normalized t
    q.σ*(t*w)^2 + q.τ*(t^3*u)*(t*w) + q.υ*(t^3*u)^2 =
      p.σ*w^2 + p.τ*u*w + p.υ*u^2 := by
  simp only [normalized, scaled]
  field_simp
  ring

theorem normalized_fifth (p : Quintic) {t : ℂ} (ht : t ≠ 0) (h : (t^2)^4 = -p.d) (u w : ℂ) :
    let q := p.normalized t
    q.n4*(t*w)^4 + q.n3*(t^3*u)*(t*w)^3 + q.n2*(t^3*u)^2*(t*w)^2 +
      q.n1*(t^3*u)^3*(t*w) + q.n0*(t^3*u)^4 =
      p.n4*w^4 + p.n3*u*w^3 + p.n2*u^2*w^2 + p.n1*u^3*w + p.n0*u^4 := by
  let q := p.normalized t
  have hb : q.b * (t^2)^2 = p.b := div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ht))
  have hc : q.c * (t^2)^3 = p.c := div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ht))
  have hd : q.d * (t^2)^4 = p.d := by change -1 * _ = _; rw [h, neg_one_mul, neg_neg]
  have he : q.e * (t^2)^5 = p.e := div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ht))
  have hs : q.σ * t^2 = p.σ := div_mul_cancel₀ _ (pow_ne_zero _ ht)
  have hr : q.τ * t^4 = p.τ := div_mul_cancel₀ _ (pow_ne_zero _ ht)
  have hv : q.υ * t^6 = p.υ := div_mul_cancel₀ _ (pow_ne_zero _ ht)
  simp only [n4, n3, n2, n1, n0, ← hb, ← hc, ← hd, ← he, ← hs, ← hr, ← hv]
  ring

#print axioms normalized_third
#print axioms normalized_fifth
end
end Bolza.Quintic
