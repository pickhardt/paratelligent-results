import GeoHilbertSmooth

/-!
The smooth functions A need no topology and need not be taken modulo
constants. The image of ∂ gives the quotient by zero Dirichlet energy.
Its closure in the space of square-integrable differentials gives the
completion. Stokes makes conjugation well defined on the quotient.
-/
namespace Bolza.GeoHilbert
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

structure Raw (U A : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] where
  eta : Fin 2 → U
  orthonormal : Orthonormal ℂ eta
  del : A →ₗ[ℂ] U
  j : A →ₗ[ℝ] A
  involution : Function.Involutive j
  stokes : ∀ w z : A, ⟪del (j z),del w⟫_ℂ = ⟪del (j w),del z⟫_ℂ
  hol : Submodule ℂ U
  riemannRoch : Module.finrank ℂ hol = 2
  eta_mem : ∀ i, eta i ∈ hol
  closed : ∀ y ∈ hol, ∀ w : A, ⟪y,del w⟫_ℂ = 0
  forms : Set U
  dense_forms : Dense forms
  hodge : ∀ x ∈ forms, ∃ w : A, ∃ y ∈ hol, x = del w + y

namespace Raw
variable {U A : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] (r : Raw U A)

abbrev W : Submodule ℂ U := (LinearMap.range r.del).topologicalClosure

def toW : A →ₗ[ℝ] r.W :=
  (r.del.restrictScalars ℝ).codRestrict (r.W.restrictScalars ℝ)
    (fun a => (LinearMap.range r.del).le_topologicalClosure ⟨a,rfl⟩)

theorem dense : Dense (Set.range r.toW) := by
  intro x
  apply closure_subtype.mpr
  apply closure_mono _ x.property
  rintro _ ⟨a,rfl⟩
  exact ⟨r.toW a,⟨a,rfl⟩,rfl⟩

abbrev tests := LinearMap.range r.toW

abbrev toTest : A →ₗ[ℝ] r.tests := r.toW.rangeRestrict

theorem onto : Function.Surjective r.toTest := r.toW.surjective_rangeRestrict

theorem ker_j {a : A} (h : r.del a = 0) : r.del (r.j a) = 0 := by
  have e := r.stokes (r.j a) a
  rw [r.involution, h, inner_zero_left] at e
  exact inner_self_eq_zero.mp e

theorem descend {a b : A} (h : r.toTest a = r.toTest b) :
    r.toTest (r.j a) = r.toTest (r.j b) := by
  have he : r.del a = r.del b := congrArg (fun x : r.tests => ((x : r.W) : U)) h
  have e := r.ker_j (a := a-b) (by rw [map_sub, he, sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at e
  exact Subtype.ext (Subtype.ext e)

private def out (x : r.tests) : A := (r.onto x).choose

private def act (x : r.tests) := r.toTest (r.j (r.out x))

private theorem act_toTest (a : A) : r.act (r.toTest a) = r.toTest (r.j a) :=
  r.descend (r.onto (r.toTest a)).choose_spec

def jTests : r.tests →ₗ[ℝ] r.tests where
  toFun := r.act
  map_add' x y := by
    obtain ⟨a,rfl⟩ := r.onto x
    obtain ⟨b,rfl⟩ := r.onto y
    rw [← map_add, r.act_toTest, r.act_toTest, r.act_toTest, map_add, map_add]
  map_smul' c x := by
    obtain ⟨a,rfl⟩ := r.onto x
    rw [← map_smul, r.act_toTest, r.act_toTest, map_smul, map_smul, RingHom.id_apply]

theorem jTests_toTest (a : A) : r.jTests (r.toTest a) = r.toTest (r.j a) :=
  r.act_toTest a

#print axioms dense
#print axioms descend
#print axioms jTests_toTest
end Raw
end
end Bolza.GeoHilbert
