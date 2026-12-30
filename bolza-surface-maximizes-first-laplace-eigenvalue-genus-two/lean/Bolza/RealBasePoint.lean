import RealQuintic
import PeriodSymAtlas

/-! Both descriptions of the compact Bolza curve have the same
affine and reciprocal coordinates, including the point at infinity. -/
namespace Bolza.Geo.Quintic
open PeriodSym.Curve
noncomputable section
set_option maxHeartbeats 1200000

def baseAffine : {z : ℂ × ℂ // z.2^2 = base.f z.1} ≃ Affine where
  toFun z := ⟨z.val.1,z.val.2,z.property⟩
  invFun p := ⟨(p.x,p.y),p.equation⟩
  left_inv _ := rfl
  right_inv _ := rfl

def basePoint : base.Curve ≃ Point := Equiv.optionCongr baseAffine

theorem basePoint_none : basePoint none = none := rfl

theorem basePoint_aff (z : ℂ × ℂ) (h : z.2^2 = base.f z.1) :
    basePoint (base.aff z) = some ⟨z.1,z.2,h⟩ := by
  rw [aff_eq _ _ h]
  rfl

theorem basePoint_finite (z : ℂ × ℂ) (h : z.2^2 = base.f z.1) :
    Coordinates false (basePoint (base.aff z)) z := by
  rw [basePoint_aff z h]
  exact Coordinates.base _

theorem base_rev (u : ℂ) : base.rev u = -P u := by
  by_cases hu : u = 0
  · simp [hu,rev,P]
  change u^6 * ((u⁻¹)^5 - u⁻¹) = -(u^5 - u)
  field_simp
  ring

theorem basePoint_infinite (z : ℂ × ℂ) (h : z.2^2 = base.rev z.1) :
    Coordinates true (basePoint (base.inf z)) z := by
  rcases z with ⟨u,v⟩
  change v^2 = base.rev u at h
  by_cases hu : u = 0
  · subst u
    have hv : v = 0 := by simpa [rev] using h
    subst v
    rw [inf,if_pos rfl,basePoint_none]
    exact Coordinates.pole
  have eq : (v/u^3)^2 = base.f u⁻¹ := by
    rw [div_pow,h,rev,← pow_mul]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hu)
  let p : Affine := ⟨u⁻¹,v/u^3,eq⟩
  have e : reciprocal (p.x,p.y) = (u,v) := by
    simpa only [reciprocal,one_div,p] using
      reciprocal_twice (z := (u,v)) hu
  rw [inf,if_neg hu,basePoint_aff _ eq]
  have ho := Coordinates.other p (inv_ne_zero hu)
  rw [e] at ho
  exact ho

theorem basePoint_coordinates (i : Bool) (p : base.Curve) (z : ℂ × ℂ) :
    Coordinates i (basePoint p) z ↔
      if i then z.2^2 = base.rev z.1 ∧ base.inf z = p
      else z.2^2 = base.f z.1 ∧ base.aff z = p := by
  cases i
  · change Coordinates false (basePoint p) z ↔ z.2^2 = base.f z.1 ∧ base.aff z = p
    constructor
    · intro h
      have e : z.2^2 = base.f z.1 := h.equation
      exact ⟨e,basePoint.injective ((basePoint_finite z e).unique h)⟩
    · rintro ⟨h,rfl⟩
      exact basePoint_finite _ h
  · change Coordinates true (basePoint p) z ↔ z.2^2 = base.rev z.1 ∧ base.inf z = p
    constructor
    · intro h
      have e : z.2^2 = base.rev z.1 := by rw [base_rev]; exact h.equation
      exact ⟨e,basePoint.injective ((basePoint_infinite z e).unique h)⟩
    · rintro ⟨h,rfl⟩
      exact basePoint_infinite _ h

#print axioms basePoint_aff
#print axioms basePoint_coordinates
end
end Bolza.Geo.Quintic
