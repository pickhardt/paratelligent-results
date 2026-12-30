import KMobiusLiftCharts

/-! # The action on the double cover

A weighted homogeneous representative changes by the matrix on its
first two entries and by the square root of the sextic multiplier on
the third. The inverse matrix in this model is the adjugate, so its
third entry is scaled by the cube of the determinant divided by the
original multiplier.
-/
namespace Bolza.Geo.Mobius
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

def send (m : Mobius) (Q : Quintic) (s x y w : ℂ) :=
  out Q (m.numerator x y) (m.denominator x y) (s*w)

def liftMap (m : Mobius) (P Q : Quintic) (s : ℂ) : P.Curve → Q.Curve
  | none => m.send Q s 1 0 0
  | some z => m.send Q s z.val.1 1 z.val.2

theorem send_scale (m : Mobius) (Q : Quintic) (s x y w t : ℂ) (ht : t ≠ 0) :
    m.send Q s (x*t) (y*t) (w*t^3) = m.send Q s x y w := by
  unfold send numerator denominator
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    ← add_mul,← add_mul,out_scale _ _ _ _ _ ht]

theorem lift_out (m : Mobius) (P Q : Quintic) (s x y w : ℂ)
    (nz : x ≠ 0 ∨ y ≠ 0) (eq : w^2 = form P x y) :
    m.liftMap P Q s (out P x y w) = m.send Q s x y w := by
  by_cases hy : y = 0
  · subst y
    have hx := nz.resolve_right (not_not.mpr rfl)
    have hw : w = 0 := by simpa [form] using eq
    subst w
    simpa [out,liftMap,mul_inv_cancel₀ hx] using send_scale m Q s x 0 0 x⁻¹ (inv_ne_zero hx)
  have e : (w/y^3)^2 = P.f (x/y) := by
    rw [div_pow,← pow_mul,eq]
    exact (normalize_front P x y w hy).2
  rw [(normalize_front P x y w hy).1,P.aff_eq _ e,liftMap]
  simpa only [div_eq_mul_inv,inv_pow,mul_inv_cancel₀ hy] using
    send_scale m Q s x y w y⁻¹ (inv_ne_zero hy)

theorem represent (P : Quintic) (z : P.Curve) :
    ∃ x y w : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ w^2 = form P x y ∧ out P x y w = z := by
  cases z with
  | none => exact ⟨1,0,0,Or.inl one_ne_zero,by simp [form],by simp [out]⟩
  | some v =>
    refine ⟨v.val.1,1,v.val.2,Or.inr one_ne_zero,?_,?_⟩
    · rw [form_front]
      exact v.property
    · rw [out_front,P.aff_eq _ v.property]

variable {m : Mobius} {P Q : Quintic} {s : ℂ} (h : m.Pulls P Q s)

include h in
theorem Pulls.equation {x y w : ℂ} (nz : x ≠ 0 ∨ y ≠ 0) (eq : w^2 = form P x y) :
    (s*w)^2 = form Q (m.numerator x y) (m.denominator x y) := by rw [h x y nz,mul_pow,eq]

include h in
theorem Pulls.abscissa_map (z : P.Curve) :
    abscissa Q (m.liftMap P Q s z) = m.act (abscissa P z) := by
  obtain ⟨x,y,w,nz,eq,rfl⟩ := represent P z
  rw [lift_out _ _ _ _ _ _ _ nz eq,send,project_out _ _ _ _ (h.equation nz eq),
    project_out _ _ _ _ eq,m.act_project x y nz]
  rfl

include h in
theorem Pulls.left_inverse (ns : s ≠ 0) :
    Function.LeftInverse (m.inverse.liftMap Q P ((m.a*m.d-m.b*m.c)^3 / s)) (m.liftMap P Q s) := by
  intro z
  obtain ⟨x,y,w,nz,eq,rfl⟩ := represent P z
  rw [lift_out _ _ _ _ _ _ _ nz eq,send,lift_out _ _ _ _ (m.numerator x y) (m.denominator x y) _ (m.nonzero x y nz)
    (h.equation nz eq),send]
  have a : m.inverse.numerator (m.numerator x y) (m.denominator x y) =
      x*(m.a*m.d-m.b*m.c) := by unfold numerator denominator inverse; ring
  have b : m.inverse.denominator (m.numerator x y) (m.denominator x y) =
      y*(m.a*m.d-m.b*m.c) := by unfold numerator denominator inverse; ring
  rw [a,b,← mul_assoc,div_mul_cancel₀ _ ns,mul_comm _ w,out_scale P _ _ _ _ m.det]

include h in
theorem Pulls.bijective (ns : s ≠ 0) : Function.Bijective (m.liftMap P Q s) := by
  refine ⟨(h.left_inverse ns).injective,?_⟩
  have n := (pulls_inverse h ns).left_inverse (div_ne_zero (pow_ne_zero 3 m.det) ns)
  have a : m.inverse.inverse = m := by cases m; simp [inverse]
  have b : m.inverse.a*m.inverse.d - m.inverse.b*m.inverse.c = m.a*m.d-m.b*m.c := by
    unfold inverse
    ring
  have t : (m.a*m.d-m.b*m.c)^3 / ((m.a*m.d-m.b*m.c)^3 / s) = s := by
    field_simp [m.det]
  rw [a,b,t] at n
  exact n.surjective

#print axioms Pulls.bijective
#print axioms Pulls.abscissa_map
end
end Bolza.Geo.Mobius
