import GeoProductsCoeffs

/-! In the genus-two hyperelliptic chart the holomorphic quadratic
differentials are the degree-at-most-two numerators times dx²/(x⁵−x).
Both pullbacks below are built from this description. -/
namespace Bolza.GeoProducts
open PeriodSym.Curve
open Complex (I)
noncomputable section
set_option maxHeartbeats 900000
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

abbrev Pencil (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] :=
  Q ≃ₗ[ℂ] (Fin 3 → ℂ)

namespace Pencil
variable (c : Pencil Q)

def eval (z : ℂ) : Q →ₗ[ℂ] ℂ where
  toFun q := (c q 0 + z*c q 1 + z^2*c q 2) / P z
  map_add' q r := by simp only [map_add,Pi.add_apply]; ring
  map_smul' a q := by simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def form (a b d : ℂ) : Q := c.symm ![a,b,d]

theorem value (a b d z : ℂ) :
    c.eval z (c.form a b d) = (a + z*b + z^2*d) / P z := by
  simp [eval,form]

theorem eval_apply (q : Q) (z : ℂ) :
    c.eval z q = (c q 0 + z*c q 1 + z^2*c q 2) / P z := rfl

def turn : Q →ₗ[ℂ] Q where
  toFun q := c.form (I*c q 0) (-c q 1) (-I*c q 2)
  map_add' q r := by
    apply c.injective
    simp only [form,map_add,LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a q := by
    apply c.injective
    simp only [form,map_smul,LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp <;> ring

def mix : Q →ₗ[ℂ] Q where
  toFun q := c.form ((c q 0-c q 1+c q 2)/2) (-c q 0+c q 2) ((c q 0+c q 1+c q 2)/2)
  map_add' q r := by
    apply c.injective
    simp only [form,map_add,LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a q := by
    apply c.injective
    simp only [form,map_smul,LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp <;> ring

theorem turn_eval (q : Q) (u : ℂ) (h : P u ≠ 0) :
    c.eval u (c.turn q) = deriv spin u ^ 2 * c.eval (spin u) q := by
  change c.eval u (c.form _ _ _) = _
  rw [c.value,eval_apply,spin_poly,spin_deriv]
  unfold spin
  have nz := Complex.I_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq,show I^3 = -I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

theorem mix_eval (q : Q) (u : ℂ) (h : P u ≠ 0) :
    c.eval u (c.mix q) = deriv swap u ^ 2 * c.eval (swap u) q := by
  change c.eval u (c.form _ _ _) = _
  have nz := regular h
  have scale (z : ℂ) : deriv swap u ^ 2 * (z / P (swap u)) = (u-1)^2/2 * (z/P u) := by
    rw [swap_deriv nz,swap_poly nz]
    field_simp
    ring
  rw [c.value,eval_apply,scale]
  have sp : (u-1)*swap u = u+1 := by
    rw [swap,mul_div_cancel₀ _ nz]
  have f : (u-1)^2 * (c q 0 + swap u * c q 1 + swap u ^ 2 * c q 2) =
      (u-1)^2*c q 0 + (u-1)*(u+1)*c q 1 + (u+1)^2*c q 2 := by
    calc
      _ = (u-1)^2*c q 0 + (u-1)*((u-1)*swap u)*c q 1 + ((u-1)*swap u)^2*c q 2 := by ring
      _ = _ := by rw [sp]
  rw [show (u-1)^2/2 * ((c q 0 + swap u*c q 1 + swap u^2*c q 2) / P u) =
    (u-1)^2 * (c q 0 + swap u*c q 1 + swap u^2*c q 2) / 2 / P u by ring,f]
  ring

#print axioms turn_eval
#print axioms mix_eval
end Pencil
end
end Bolza.GeoProducts
