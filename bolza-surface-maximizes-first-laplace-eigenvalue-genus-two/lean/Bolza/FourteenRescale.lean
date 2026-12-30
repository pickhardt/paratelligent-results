import RealModuli
import Chart
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Scaling the centered quintic. The coefficient of the linear term
becomes −1 by choosing a fourth root of −d. The accessory parameters
belong to the new coordinate. They do not enter the branch divisor.
The projective map from the normalized model to the original model
fixes infinity and multiplies the affine coordinate by a. -/
namespace Bolza.Quintic
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def scaled (p : Quintic) (a σ τ υ : ℂ) : Quintic :=
  ⟨p.b/a^2,p.c/a^3,-1,p.e/a^5,σ,τ,υ⟩

theorem fourth (p : Quintic) (hd : p.d ≠ 0) :
    ∃ a : ℂ, a^4 = -p.d ∧ a ≠ 0 := by
  have h := Complex.cpow_nat_inv_pow (-p.d) (n := 4) (by decide)
  refine ⟨_,h,?_⟩
  intro e
  rw [e,zero_pow (by decide : 4 ≠ 0)] at h
  exact (neg_ne_zero.mpr hd) h.symm

theorem scaled_eval (p : Quintic) {a : ℂ} (ha : a^4 = -p.d) (hne : a ≠ 0)
    (σ τ υ z : ℂ) : p.eval (a*z) = a^5*(p.scaled a σ τ υ).eval z := by
  have hd : p.d = -(a^4) := by rw [ha,neg_neg]
  simp only [eval,scaled,hd]
  field_simp
  ring

theorem scaled_coeffs (p : Quintic) {a : ℂ} (hne : a ≠ 0) (σ τ υ : ℂ) :
    let q := p.scaled a σ τ υ
    q.b*a^2 = p.b ∧ q.c*a^3 = p.c ∧ q.e*a^5 = p.e ∧ q.d = -1 :=
  ⟨div_mul_cancel₀ _ (pow_ne_zero 2 hne),div_mul_cancel₀ _ (pow_ne_zero 3 hne),
    div_mul_cancel₀ _ (pow_ne_zero 5 hne),rfl⟩

private theorem branch_scale (P Q : Geo.Quintic) {a : ℂ} (hne : a ≠ 0)
    (h : ∀ z, P.f (a*z) = a^5*Q.f z) : Q.moduli = P.moduli := by
  let m : Geo.Mobius := ⟨a,0,0,1,by simpa using hne⟩
  have finite (z : ℂ) : m.act (some z) = some (a*z) := by
    simp [m,Geo.Mobius.act,Geo.Mobius.project]
  have inf : m.act none = none := by simp [m,Geo.Mobius.act,Geo.Mobius.project]
  have equiv (z : Option ℂ) : m.act z ∈ P.branch ↔ z ∈ Q.branch := by
    cases z with
    | none => simp only [inf,P.infinity_branch,Q.infinity_branch]
    | some z =>
      rw [finite,P.finite_branch,Q.finite_branch,h,mul_eq_zero,or_iff_right (pow_ne_zero 5 hne)]
  refine (Q.moduli_eq P).mpr ⟨m,Set.ext fun z => ?_⟩
  obtain ⟨w,rfl⟩ := m.act_bijective.2 z
  exact ⟨fun ⟨v,hv,e⟩ => e ▸ (equiv v).mpr hv,fun hw => ⟨w,(equiv w).mp hw,rfl⟩⟩

theorem scaled_moduli (p : Quintic) {a : ℂ} (ha : a^4 = -p.d) (hne : a ≠ 0)
    (σ τ υ : ℂ) (Y : Geo.Quintic) (hY : Y.f = p.eval) (s : PC.Parameters)
    (hb : s.b = (p.scaled a σ τ υ).b) (hc : s.c = (p.scaled a σ τ υ).c)
    (he : s.e = (p.scaled a σ τ υ).e) : (Geo.Quintic.target s).moduli = Y.moduli := by
  apply branch_scale _ _ hne
  intro z
  rw [hY,p.scaled_eval ha hne σ τ υ]
  change _ = a^5 * s.poly 1 z
  rw [PC.Parameters.poly,hb,hc,he,eval]
  simp only [scaled]
  ring

#print axioms fourth
#print axioms scaled_eval
#print axioms scaled_coeffs
#print axioms scaled_moduli
end
end Bolza.Quintic
