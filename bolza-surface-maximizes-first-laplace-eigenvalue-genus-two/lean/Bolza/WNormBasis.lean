import WNormGram
import Mathlib.Analysis.InnerProductSpace.Projection

/-! # Six real directions from three quadratic differentials

The complex coefficients in the normalized expansion have real and
imaginary parts corresponding to the two parity families. The real
dimension of the ambient harmonic space is the only rank input. -/
namespace Bolza.Quasi.Weight
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {v : Fin 3 → E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem power (hv : Orthonormal ℂ v) (c : Fin 3 → ℂ) :
    ‖∑ i, c i • v i‖^2 = ∑ i, ‖c i‖^2 := by
  apply Complex.ofReal_injective
  have t := hv.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at t
  simp only [Complex.conj_mul'] at t
  rw [Complex.ofReal_sum,Complex.ofReal_pow]
  simp_rw [Complex.ofReal_pow]
  exact t

theorem six (hv : Orthonormal ℂ v) :
    Module.finrank ℝ (Submodule.span ℂ (Set.range v)) = 6 := by
  have h : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  rw [← Module.finrank_mul_finrank ℝ ℂ _,finrank_span_eq_card hv.linearIndependent,
    Fintype.card_fin,h]

theorem span (hv : Orthonormal ℂ v)
    (H : Submodule ℝ E) (rank : Module.finrank ℝ H = 6)
    (h : ∀ i, v i ∈ H) (hi : ∀ i, (-Complex.I) • v i ∈ H) :
    (Submodule.span ℂ (Set.range v)).restrictScalars ℝ = H := by
  letI : FiniteDimensional ℝ H := FiniteDimensional.of_finrank_pos (by rw [rank]; decide)
  apply Submodule.eq_of_le_of_finrank_eq _ ((six hv).trans rank.symm)
  intro x hx
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v:=v)).mp hx
  apply H.sum_mem
  intro i _
  have e : c i • v i = (c i).re • v i + (-(c i).im) • ((-Complex.I) • v i) := by
    rw [← smul_assoc,Complex.real_smul,Complex.ofReal_neg,neg_mul_neg,
      ← IsScalarTower.algebraMap_smul ℂ (c i).re (v i),← add_smul]
    exact congrArg (fun a : ℂ => a • v i) (Complex.re_add_im (c i)).symm
  rw [e]
  exact H.add_mem (H.smul_mem _ (h i)) (H.smul_mem _ (hi i))

theorem expand (hv : Orthonormal ℂ v)
    (H : Submodule ℝ E) (rank : Module.finrank ℝ H = 6)
    (h : ∀ i, v i ∈ H) (hi : ∀ i, (-Complex.I) • v i ∈ H) (x : E) (hx : x ∈ H) :
    ∃ u w : Fin 3 → ℝ, x = ∑ i, ((w i : ℂ) - Complex.I * (u i : ℂ)) • v i ∧
      ‖x‖^2 = ∑ i, ((u i)^2 + (w i)^2) := by
  have hspan : x ∈ Submodule.span ℂ (Set.range v) := by
    rw [← span hv H rank h hi] at hx
    exact hx
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  refine ⟨fun i => -(c i).im,fun i => (c i).re,?_,?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_neg,mul_neg,sub_neg_eq_add,mul_comm Complex.I,Complex.re_add_im]
  · rw [power hv c]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring

#print axioms power
#print axioms six
#print axioms span
#print axioms expand
end
end Bolza.Quasi.Weight
