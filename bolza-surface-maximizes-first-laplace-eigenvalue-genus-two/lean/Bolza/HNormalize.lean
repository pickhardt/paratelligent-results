import RealBranch
import ChartNorm
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # A centered unit-radius quintic in each moduli class

Translate by the mean of the five finite roots. Among them choose
one furthest from that mean and send it to 1 by a complex dilation.
The normalized polynomial has no fourth-order term. The affine
map extends across infinity and preserves the projective branch
divisor, so the moduli point is unchanged.
-/
namespace Bolza.Geo
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

namespace Quintic

private theorem extremal_root (p : Quintic) (h : ℂ) :
    ∃ a : ℂ, a ≠ 0 ∧ p.f (a + h) = 0 ∧
      ∀ y, p.f y = 0 → ‖y - h‖ ≤ ‖a‖ := by
  let S := {y | p.f y = 0}
  have large : 1 < S.ncard := by unfold S; rw [p.five]; norm_num
  obtain ⟨b,hb,ne⟩ := Set.exists_ne_of_one_lt_ncard large h
  obtain ⟨w,hw,maximal⟩ := Set.exists_max_image S (fun y => ‖y - h‖)
    (p.horner.count p.simple).1 ⟨b,hb⟩
  have pos : 0 < ‖w - h‖ := (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le (maximal b hb)
  exact ⟨w-h,norm_pos_iff.mp pos,by rw [sub_add_cancel]; exact hw,maximal⟩

private theorem affine_class (p q : Quintic) {a h : ℂ} (ha : a ≠ 0)
    (e : ∀ z, p.f (a*z + h) = 0 ↔ q.f z = 0) : q.moduli = p.moduli := by
  let m : Mobius := ⟨a,h,0,1,by simpa using ha⟩
  have finite (z : ℂ) : m.act (some z) = some (a*z + h) := by
    simp [m,Mobius.act,Mobius.project]
  have inf : m.act none = none := by simp [m,Mobius.act,Mobius.project]
  have same (z : Option ℂ) : m.act z ∈ p.branch ↔ z ∈ q.branch := by
    cases z with
    | none => simp only [inf,p.infinity_branch,q.infinity_branch]
    | some z => rw [finite,p.finite_branch,q.finite_branch,e]
  refine (q.moduli_eq p).mpr ⟨m,Set.ext fun z => ?_⟩
  obtain ⟨w,rfl⟩ := m.act_bijective.2 z
  exact ⟨fun ⟨v,hv,r⟩ => r ▸ (same v).mpr hv,fun hw => ⟨w,(same w).mp hw,rfl⟩⟩

private theorem shifted_coefficients (p : Quintic) {A B C D E a : ℂ}
    (poly : ∀ x, p.f x = x^5 + A*x^4 + B*x^3 + C*x^2 + D*x + E)
    (ha : a ≠ 0) :
    let h := -A/5
    ∃ b c l e : ℂ, (fun z => p.f (a*z+h) / a^5) = (Bolza.Quintic.mk b c l e 0 0 0).eval := by
  intro h
  refine ⟨((10*h^2 + 4*A*h + B)*a^3)/a^5,
    ((10*h^3 + 6*A*h^2 + 3*B*h + C)*a^2)/a^5,
    ((5*h^4 + 4*A*h^3 + 3*B*h^2 + 2*C*h + D)*a)/a^5,p.f h/a^5,?_⟩
  funext z
  simp only [Bolza.Quintic.eval,poly]
  rw [div_eq_iff (pow_ne_zero 5 ha)]
  simp only [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ (pow_ne_zero 5 ha)]
  unfold h
  ring

theorem centered_representative (p : Quintic) :
    ∃ q : Quintic, q.moduli = p.moduli ∧
      (∃ b c l e : ℂ, q.f = (Bolza.Quintic.mk b c l e 0 0 0).eval) ∧
      (∀ z, q.f z = 0 → ‖z‖ ≤ 1) ∧ q.f 1 = 0 := by
  obtain ⟨A,B,C,D,E,poly⟩ := p.monic
  let h := -A/5
  obtain ⟨a,ha,root,mx⟩ := p.extremal_root h
  let F := fun z => p.f (a*z+h) / a^5
  have roots (z : ℂ) : p.f (a*z+h) = 0 ↔ F z = 0 := by
    rw [show F z = p.f (a*z+h) / a^5 from rfl, div_eq_zero_iff,or_iff_left (pow_ne_zero 5 ha)]
  obtain ⟨b,c,l,e,coeff⟩ := p.shifted_coefficients poly ha
  have monic : ∃ u v w r s : ℂ, ∀ z, F z = z^5 + u*z^4 + v*z^3 + w*z^2 + r*z + s := by
    refine ⟨0,b,c,l,e,fun z => ?_⟩
    exact (congrFun coeff z).trans (by simp [Bolza.Quintic.eval])
  have simple (z : ℂ) (hz : F z = 0) : deriv F z ≠ 0 := by
    have t : HasDerivAt (fun w => a*w+h) a z := by
      simpa only [mul_one] using (((hasDerivAt_id' z).const_mul a).add_const h)
    have u := ((p.horner.diff (a*z+h)).hasDerivAt.comp z t).div_const (a^5)
    exact u.deriv.trans_ne (div_ne_zero
      (mul_ne_zero (p.simple _ ((roots z).mpr hz)) ha) (pow_ne_zero 5 ha))
  let q : Quintic := ⟨F,monic,simple⟩
  refine ⟨q,affine_class p q ha roots,⟨b,c,l,e,coeff⟩,?_,(roots 1).mp (by rwa [mul_one])⟩
  intro z hz
  have bnd := mx _ ((roots z).mpr hz)
  rw [add_sub_cancel_right,norm_mul] at bnd
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (norm_pos_iff.mpr ha)

#print axioms centered_representative
end Quintic

theorem normalized_quintic (x : Moduli) :
    ∃ q : Quintic, q.moduli = x ∧
      (∃ b c l e : ℂ, q.f = (Bolza.Quintic.mk b c l e 0 0 0).eval) ∧
      (∀ z, q.f z = 0 → ‖z‖ ≤ 1) ∧ ∃ z, ‖z‖ = 1 ∧ q.f z = 0 := by
  obtain ⟨p,rfl⟩ := Quintic.onto x
  obtain ⟨q,h,f,r,k⟩ := p.centered_representative
  exact ⟨q,h,f,r,1,norm_one,k⟩

#print axioms normalized_quintic
end
end Bolza.Geo
