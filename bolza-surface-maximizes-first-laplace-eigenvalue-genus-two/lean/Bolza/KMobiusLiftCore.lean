import KMobius
import RealCurveSeparation

/-! # The branch equation in homogeneous coordinates

The sextic vanishes at infinity. Thus the identity on the affine locus
also holds at a pole of the fractional transformation and at the source
point at infinity. The third coordinate has weight three.
-/
namespace Bolza.Geo.Mobius
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

def abscissa (P : Quintic) : P.Curve → Option ℂ
  | none => none
  | some z => some z.val.1

def form (P : Quintic) (x y : ℂ) := y^6 * P.f (x/y)

def out (P : Quintic) (x y w : ℂ) :=
  if y = 0 then (none : P.Curve) else P.aff (x/y,w/y^3)

def numerator (m : Mobius) (x y : ℂ) := m.a*x + m.b*y
def denominator (m : Mobius) (x y : ℂ) := m.c*x + m.d*y

theorem form_scale (P : Quintic) (x y t : ℂ) (ht : t ≠ 0) :
    form P (x*t) (y*t) = t^6 * form P x y := by
  rw [form,form,mul_div_mul_right _ _ ht,mul_pow]
  ring

theorem out_scale (P : Quintic) (x y w t : ℂ) (ht : t ≠ 0) :
    out P (x*t) (y*t) (w*t^3) = out P x y w := by
  by_cases h : y = 0
  · simp [out,h]
  simp only [out,if_neg h,if_neg (mul_ne_zero h ht),mul_div_mul_right _ _ ht,mul_pow,
    mul_div_mul_right _ _ (pow_ne_zero 3 ht)]

theorem form_zero (P : Quintic) (x y : ℂ) : form P x y = 0 ↔ project x y ∈ P.branch := by
  by_cases h : y = 0
  · simp [form,project,h,P.infinity_branch]
  rw [form,project,if_neg h,P.finite_branch,mul_eq_zero]
  exact or_iff_right (pow_ne_zero 6 h)

variable {P Q : Quintic} {s : ℂ}

def Pulls (m : Mobius) (P Q : Quintic) (s : ℂ) :=
  ∀ x y, x ≠ 0 ∨ y ≠ 0 → form Q (m.numerator x y) (m.denominator x y) = s^2 * form P x y

theorem pull_exists (m : Mobius) (h : m.act '' P.branch = Q.branch) :
    ∃ s : ℂ, s ≠ 0 ∧ m.Pulls P Q s := by
  obtain ⟨k,nz,g⟩ := m.sextic h
  refine ⟨k,nz,fun x y xy => ?_⟩
  by_cases branch : project x y ∈ P.branch
  · have q : m.act (project x y) ∈ Q.branch := h ▸ Set.mem_image_of_mem m.act branch
    rw [m.act_project x y xy] at q
    rw [(form_zero P x y).mpr branch,mul_zero]
    exact (form_zero Q _ _).mpr q
  have yn : y ≠ 0 := by
    intro e
    exact branch (by rw [project,if_pos e];exact P.infinity_branch)
  have dn : m.c * (x/y) + m.d ≠ 0 := by
    intro e
    have q : m.act (project x y) ∈ Q.branch := by
      rw [project,if_neg yn,act,project,if_pos e]
      exact Q.infinity_branch
    rw [← h] at q
    obtain ⟨z,hz,eq⟩ := q
    exact branch ((m.act_bijective.1 eq) ▸ hz)
  have den : m.denominator x y = (m.c*(x/y)+m.d)*y := by
    rw [denominator,add_mul,mul_assoc,div_mul_cancel₀ _ yn]
  have num : m.numerator x y = (m.a*(x/y)+m.b)*y := by
    rw [numerator,add_mul,mul_assoc,div_mul_cancel₀ _ yn]
  rw [den,num,form_scale Q _ _ _ yn,form,g _ dn,form]
  ring

theorem pulls_inverse {m : Mobius} (h : m.Pulls P Q s) (ns : s ≠ 0) :
    m.inverse.Pulls Q P ((m.a*m.d-m.b*m.c)^3 / s) := by
  intro x y xy
  have e := h _ _ (m.inverse.nonzero x y xy)
  have a : m.numerator (m.inverse.a*x + m.inverse.b*y) (m.inverse.c*x + m.inverse.d*y) =
      x*(m.a*m.d-m.b*m.c) := by unfold numerator inverse; ring
  have b : m.denominator (m.inverse.a*x + m.inverse.b*y) (m.inverse.c*x + m.inverse.d*y) =
      y*(m.a*m.d-m.b*m.c) := by unfold denominator inverse; ring
  rw [a,b,form_scale Q _ _ _ m.det] at e
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 ns),← pow_mul]
  simpa only [numerator,denominator,mul_comm _ (s^2)] using e.symm

#print axioms pull_exists
#print axioms pulls_inverse
end
end Bolza.Geo.Mobius
