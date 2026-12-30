import GeoHilbert
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-! Smooth Hodge theory suffices. On the dense real space of smooth
primitives, Stokes implies that conjugation preserves the Dirichlet norm.
It therefore extends to an involution of the completion. -/
namespace Bolza.GeoHilbert
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

structure Smooth (U W : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  eta : Fin 2 → U
  orthonormal : Orthonormal ℂ eta
  del : W →ₗᵢ[ℂ] U
  tests : Submodule ℝ W
  dense : Dense (tests : Set W)
  j : tests →ₗ[ℝ] tests
  involution : Function.Involutive j
  stokes : ∀ w z : tests, ⟪del (j z),del w⟫_ℂ = ⟪del (j w),del z⟫_ℂ
  hol : Submodule ℂ U
  riemannRoch : Module.finrank ℂ hol = 2
  eta_mem : ∀ i, eta i ∈ hol
  closed : ∀ y ∈ hol, ∀ w : tests, ⟪y,del w⟫_ℂ = 0
  forms : Set U
  dense_forms : Dense forms
  hodge : ∀ x ∈ forms, ∃ w : tests, ∃ y ∈ hol, x = del w + y

namespace Smooth
variable {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (s : Smooth U W)

theorem norm_j (w : s.tests) : ‖s.j w‖ = ‖w‖ := by
  have h := s.stokes w (s.j w)
  rw [s.involution] at h
  have e : ‖(w : W)‖^2 = ‖(s.j w : W)‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow]
    simpa only [inner_self_eq_norm_sq_to_K, s.del.norm_map] using h
  change ‖(s.j w : W)‖ = ‖(w : W)‖
  nlinarith only [e, norm_nonneg (w : W), norm_nonneg (s.j w : W)]

def jIsometry : s.tests →ₗᵢ[ℝ] s.tests :=
  { s.j with norm_map' := s.norm_j }

variable [CompleteSpace W]

def J : W →L[ℝ] W :=
  (s.tests.subtypeL.comp s.jIsometry.toContinuousLinearMap).extend s.tests.subtypeL
    s.dense.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing

theorem J_apply (w : s.tests) : s.J w = (s.j w : W) :=
  ContinuousLinearMap.extend_eq _ _ _ _ _

theorem involutive_J : Function.Involutive s.J := by
  have h : s.J ∘ s.J = id := by
    apply (s.J.continuous.comp s.J.continuous).ext_on s.dense continuous_id
    intro x hx
    change s.J (s.J (⟨x,hx⟩ : s.tests)) = x
    rw [s.J_apply, s.J_apply, s.involution]
  exact fun x => congrFun h x

#print axioms norm_j
#print axioms involutive_J
end Smooth
end
end Bolza.GeoHilbert
