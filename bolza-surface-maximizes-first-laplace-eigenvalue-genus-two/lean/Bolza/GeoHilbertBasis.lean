import PeriodHodgeBasis
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
Identify the space of (0,1)-forms with the complex conjugate of the space
of (1,0)-forms. Thus the two spaces have the same underlying real Hilbert
space, and the cup pairing is the inner product in reverse order.
The primitive space W is the Dirichlet completion modulo constants,
with norm measured by ∂. The operator J is conjugation on primitives.
-/
namespace Bolza.GeoHilbert
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

/-- The only dimension count concerns ordinary holomorphic differentials.
The Weyl lemma is used in its weak formulation against smooth test functions.
The two integral identities are required only on those tests. -/
structure Data (U W : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  eta : Fin 2 → U
  orthonormal : Orthonormal ℂ eta
  del : W →ₗᵢ[ℂ] U
  J : W →L[ℝ] W
  involution : Function.Involutive J
  tests : Set W
  dense : Dense tests
  hol : Submodule ℂ U
  riemannRoch : Module.finrank ℂ hol = 2
  weyl : ∀ x, (∀ w ∈ tests, ⟪x, del w⟫_ℂ = 0) → x ∈ hol
  closed : ∀ i, ∀ w ∈ tests, ⟪eta i, del w⟫_ℂ = 0
  stokes : ∀ w ∈ tests, ∀ z ∈ tests, ⟪del (J z),del w⟫_ℂ = ⟪del (J w),del z⟫_ℂ

namespace Data
variable {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (d : Data U W)

def cup : U →ₗ[ℝ] U →ₗ[ℝ] ℂ where
  toFun x :=
    { toFun := fun y => ⟪y,x⟫_ℂ
      map_add' := fun y z => inner_add_left y z x
      map_smul' := fun r y => inner_smul_real_left y x r }
  map_add' x y := by ext1 z; exact inner_add_right z x y
  map_smul' r x := by ext1 z; exact inner_smul_real_right z x r

def embed : PeriodHodge.Pair →ₗ[ℝ] U where
  toFun z := conj (z 0) • d.eta 0 + conj (z 1) • d.eta 1
  map_add' z w := by simp only [Pi.add_apply, map_add, add_smul, add_add_add_comm]
  map_smul' r z := by
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      mul_smul, Complex.coe_smul, RingHom.id_apply, smul_add]

theorem embed_single (i : Fin 2) (c : ℂ) :
    d.embed (Pi.single i c) = conj c • d.eta i := by
  fin_cases i <;> simp [embed,Pi.single_apply]

theorem unitary (z : PeriodHodge.Pair) :
    ‖d.embed z‖^2 = ‖z 0‖^2 + ‖z 1‖^2 := by
  change ‖conj (z 0) • d.eta 0 + conj (z 1) • d.eta 1‖^2 = _
  have e := d.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (by
    rw [inner_smul_left, inner_smul_right, e, mul_zero, mul_zero])]
  simp [norm_smul, d.orthonormal.norm_eq_one, sq]

theorem dual (i : Fin 2) (z : PeriodHodge.Pair) :
    ⟪d.embed z, d.eta i⟫_ℂ = z i := by
  have e := d.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have f := d.orthonormal.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  fin_cases i <;> simp [embed, inner_add_left, inner_smul_left, e, f,
    inner_self_eq_norm_sq_to_K, d.orthonormal.norm_eq_one]

#print axioms cup
#print axioms unitary
#print axioms dual
end Data
end
end Bolza.GeoHilbert
