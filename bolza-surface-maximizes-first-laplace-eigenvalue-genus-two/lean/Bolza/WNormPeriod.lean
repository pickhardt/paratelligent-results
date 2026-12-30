import WNormDirections

/-! # Passing to the period model

A holomorphic quadratic differential is represented in a local unit
frame by a complex linear evaluation. Its Beltrami representative is
the conjugate, up to a common unit phase. The Gram matrix and the
dimension of the period model now determine all coefficients for
every period direction. -/
namespace Bolza.Quasi.Weight
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {X Q : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (value : X → Q →ₗ[ℂ] ℂ)
    (hermitian : ∀ p q, ⟪p,q⟫_ℂ = ∫ x, star (value x p) * value x q ∂μ)
    (v : Fin 3 → Lp ℂ 2 μ) (hv : Orthonormal ℂ v)
    (r : X → ℂ) (unit : ∀ᵐ x ∂μ, ‖r x‖ = 1)
    (N : Fin 3 → Q)
    (rep : ∀ i, (v i : X → ℂ) =ᵐ[μ] fun x => r x * star (value x (N i)))

private theorem cancel {r : ℂ} (hr : ‖r‖ = 1) (a b : ℂ) :
    r * star a * star (r * star b) = star a * b := by
  have e : r * star r = 1 := by
    rw [mul_comm,Complex.star_def,Complex.conj_mul',hr]; norm_num
  rw [star_mul',star_star,mul_mul_mul_comm,e,one_mul]

include hermitian hv unit rep in
theorem lift_gram : Orthonormal ℂ N := by
  rw [orthonormal_iff_ite]
  intro i j
  trans ⟪v j,v i⟫_ℂ
  · rw [hermitian,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rep i,rep j,unit] with x ei ej k
    rw [RCLike.inner_apply,ei,ej]
    exact (cancel k _ _).symm
  · rw [orthonormal_iff_ite.mp hv j i]
    simp only [eq_comm]

private theorem coordinates (h : Orthonormal ℂ N) (rank : Module.finrank ℂ Q = 3)
    (x : Q) : ∃ c : Fin 3 → ℂ, ∑ i, c i • N i = x := by
  letI : FiniteDimensional ℂ Q := FiniteDimensional.of_finrank_pos (by rw [rank]; decide)
  have e : Submodule.span ℂ (Set.range N) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by
      rw [finrank_span_eq_card h.linearIndependent,Fintype.card_fin,finrank_top,rank])
  rw [← Submodule.mem_span_range_iff_exists_fun ℂ,e]
  exact Submodule.mem_top

include hermitian hv unit rep in
theorem period_directions (rank : Module.finrank ℂ Q = 3) (q : Q) :
    ∃ a b : First.V, ‖q‖^2 = First.sq a + First.sq b ∧
      (fun x => r x * star (value x q)) =ᵐ[μ] fun x =>
        ∑ i, ((b i : ℂ) - (a i : ℂ) * Complex.I) * v i x := by
  have h := lift_gram value hermitian v hv r unit N rep
  obtain ⟨c,rfl⟩ := coordinates N h rank q
  refine ⟨fun i => (c i).im,fun i => (c i).re,?_,?_⟩
  · rw [power h c,Fin.sum_univ_three,First.sq,First.sq]
    simp only [Complex.sq_norm,Complex.normSq_apply]
    ring
  · filter_upwards [ae_all_iff.mpr rep] with x ex
    rw [map_sum,star_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have a : star (c i) = ((c i).re:ℂ) - ((c i).im:ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.star_def]
    rw [map_smul,smul_eq_mul,star_mul',a,ex]
    ring

#print axioms lift_gram
#print axioms period_directions
end
end Bolza.Quasi.Weight
