import GeoFamily

/-! Converting between area conventions.
The two ordinary L² unit forms equal the monic forms divided by
sqrt(4π) times the scale of the probability-normalized pair. -/
namespace Bolza.Geo
open PC PeriodHodge
open Complex (I)
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

def κ : ℂ := (Real.sqrt (4*Real.pi) : ℂ)

theorem κ_ne : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

theorem κ_bar : conj κ = κ := Complex.conj_ofReal _

theorem κ_sq : κ^2 = 4*Real.pi := by
  rw [κ,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem conversion (z : ℂ) : factor * (-2 * I * z) = κ⁻¹ * (κ⁻¹ * z) := by
  rw [← mul_assoc (κ⁻¹),← sq, inv_pow,κ_sq,factor]
  have h : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

def normalized (r : Reference) (i : Fin 2) : Ambient := (κ * Fixed.scale)⁻¹ • r.raw i

theorem norm_read (r : Reference) (i : Fin 2) :
    r.marking (normalized r i) = (Pi.single i κ⁻¹,0) := by
  rw [normalized,map_smul,r.raw_read]
  apply Prod.ext
  · funext j
    by_cases e : j = i <;> simp [Pi.single_apply,e,mul_inv_rev,Fixed.scale_ne, mul_assoc,mul_left_comm]
  · simp

theorem conj_read (r : Reference) (i : Fin 2) :
    r.marking (bar (normalized r i)) = (0,Pi.single i κ⁻¹) := by
  rw [Reference.Canonical.conjugate,norm_read]
  apply Prod.ext <;> funext j <;> by_cases e : j = i <;> simp [reflect,Pi.single_apply,e,κ_bar]

theorem normalized_pair (i : Fin 2) (c : Cohom) :
    omega c (0, Pi.single i κ⁻¹) = κ⁻¹ * c.1 i ∧
    omega (Pi.single i κ⁻¹,0) c = κ⁻¹ * c.2 i := by
  fin_cases i <;> simp [omega,Pi.single_apply,mul_comm]

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The coefficient of the second type is stored conjugated. -/
def wedge (a b : U × U) : ℂ := ⟪b.2,a.1⟫_ℂ - ⟪a.2,b.1⟫_ℂ

structure ClosedForms (r : Reference) (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] where
  closed : U × U → Prop
  periods : U × U → Ambient
  riemann : ∀ a b, closed a → closed b →
    cross (periods a) (periods b) = -2 * I * wedge a b
  conjugate : ∀ a, closed a → closed a.swap ∧ periods a.swap = bar (periods a)
  eta : Fin 2 → U
  basic : ∀ i, closed (eta i,0) ∧ periods (eta i,0) = normalized r i

namespace ClosedForms
variable {r : Reference} (c : ClosedForms r U)

theorem anti (i : Fin 2) : c.closed (0,c.eta i) ∧
    c.periods (0,c.eta i) = bar (normalized r i) :=
  ⟨(c.conjugate _ (c.basic i).1).1, (c.conjugate _ (c.basic i).1).2.trans
     (congrArg bar (c.basic i).2)⟩

theorem first (p : r.Canonical) {a : U × U} (ha : c.closed a) (i : Fin 2) :
    ⟪c.eta i,a.1⟫_ℂ = κ * (r.marking (c.periods a)).1 i := by
  have e := p.pairing (c.periods a) (c.periods (0,c.eta i))
  rw [c.riemann _ _ ha (c.anti i).1,(c.anti i).2,conj_read,
    (normalized_pair i _).1,conversion,wedge,inner_zero_right,sub_zero] at e
  have eq := mul_left_cancel₀ (inv_ne_zero κ_ne) e
  rw [eq, mul_inv_cancel_left₀ κ_ne]

theorem second (p : r.Canonical) {a : U × U} (ha : c.closed a) (i : Fin 2) :
    ⟪a.2,c.eta i⟫_ℂ = κ * (r.marking (c.periods a)).2 i := by
  have e := p.pairing (c.periods (c.eta i,0)) (c.periods a)
  rw [c.riemann _ _ (c.basic i).1 ha,(c.basic i).2,norm_read,
    (normalized_pair i _).2,conversion,wedge,inner_zero_left,sub_zero] at e
  have eq := mul_left_cancel₀ (inv_ne_zero κ_ne) e
  rw [eq, mul_inv_cancel_left₀ κ_ne]

theorem orthonormal (p : r.Canonical) : Orthonormal ℂ c.eta := by
  rw [orthonormal_iff_ite]
  intro i j
  have e := c.first p (c.basic j).1 i
  rw [(c.basic j).2,norm_read] at e
  by_cases a : i = j <;> simpa [Pi.single_apply,a,κ_ne] using e

#print axioms orthonormal
end ClosedForms
end
end Bolza.Geo
