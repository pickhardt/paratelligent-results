import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Normalization of square-integrable forms

Apply Gram–Schmidt in the Hilbert space of equivalence classes. Its
span identity gives a coefficient matrix for the original forms.
The last step returns to their given representatives, so the resulting
integral identity uses exactly the functions entering the period map.
-/
namespace Bolza.Crossing
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {n : ℕ}

private theorem combination_ae (p : Fin n → Lp ℂ 2 ν) (a : Fin n → X → ℂ)
    (h : ∀ i, (p i : X → ℂ) =ᵐ[ν] a i) (c : Fin n → ℂ) (s : Finset (Fin n)) :
    ((∑ i ∈ s, c i • p i : Lp ℂ 2 ν) : X → ℂ) =ᵐ[ν]
      fun x => ∑ i ∈ s, c i * a i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 ν
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • p i) (∑ j ∈ s, c j • p j),
      Lp.coeFn_smul (c i) (p i),h i,ih] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]

private theorem orthonormal_integral (p : Fin n → Lp ℂ 2 ν) (a : Fin n → X → ℂ)
    (h : ∀ i, (p i : X → ℂ) =ᵐ[ν] a i) (ortho : Orthonormal ℂ p) (c : Fin n → ℂ) :
    (∫ x, ‖∑ i, c i * a i x‖^2 ∂ν) = ∑ i, ‖c i‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have e := ortho.inner_sum c c Finset.univ
  rw [L2.inner_def] at e
  simp only [Complex.ofReal_pow,Complex.conj_mul'] at e ⊢
  apply Eq.trans _ e
  apply integral_congr_ae
  filter_upwards [combination_ae p a h c Finset.univ] with x hx
  rw [hx,inner_self_eq_norm_sq_to_K]
  rfl

theorem raw_normalize_fin (a : Fin n → X → ℂ) (mem : ∀ i, MemLp (a i) 2 ν)
    (ind : ∀ v : Fin n → ℂ, (∀ᵐ x ∂ν, ∑ i, v i * a i x = 0) → v = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, ∀ c : Fin n → ℂ,
      (∫ x, ‖∑ i, c i * (∑ j, A i j * a j x)‖^2 ∂ν) = ∑ i, ‖c i‖^2 := by
  let p (i : Fin n) := (mem i).toLp (a i)
  have rep (i : Fin n) : (p i : X → ℂ) =ᵐ[ν] a i := (mem i).coeFn_toLp
  have independent : LinearIndependent ℂ p := by
    apply Fintype.linearIndependent_iff.mpr
    intro v hv i
    have h := combination_ae p a rep v Finset.univ
    rw [hv] at h
    exact congrFun (ind v (h.symm.trans (Lp.coeFn_zero ℂ 2 ν))) i
  let u := gramSchmidtNormed ℂ p
  have orth : Orthonormal ℂ u := gramSchmidt_orthonormal independent
  have span : Submodule.span ℂ (Set.range u) = Submodule.span ℂ (Set.range p) :=
    (span_gramSchmidtNormed_range (𝕜:=ℂ) p).trans (span_gramSchmidt ℂ p)
  have rows (i : Fin n) : ∃ v : Fin n → ℂ, ∑ j, v j • p j = u i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [← span]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose A hA using rows
  refine ⟨Matrix.of A,?_⟩
  intro c
  apply orthonormal_integral u (fun i x => ∑ j, A i j * a j x) _ orth c
  intro i
  rw [← hA i]
  exact combination_ae p a rep (A i) Finset.univ

/-- The two independent forms of a genus-two surface admit a single
normalization valid for every complex linear combination. -/
theorem raw_normalize (a : Fin 2 → X → ℂ) (mem : ∀ i, MemLp (a i) 2 ν)
    (ind : ∀ v : Fin 2 → ℂ, (∀ᵐ x ∂ν, ∑ i, v i * a i x = 0) → v = 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∀ c : Fin 2 → ℂ,
      (∫ x, ‖∑ i, c i * (∑ j, A i j * a j x)‖^2 ∂ν) = ∑ i, ‖c i‖^2 :=
  raw_normalize_fin a mem ind

#print axioms raw_normalize
end
end Bolza.Crossing
