import NineteenProjectRank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Completeness inside a spectral window

A nonzero family with scalar Gram matrix supported on a block of as
many basis vectors spans the entire block. Thus orthogonality against
the columns is equivalent to vanishing of all coefficients in that block.
-/
namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Spectrum.window_orthogonal (b : Spectrum H) {d : ℕ} (p : Fin d → H) {N : ℝ} (nonneg : 0 ≤ N)
    (g : RawGram p N) (nz : ∃ i, p i ≠ 0)
    (off : ℕ) (support : ∀ i k, k < off ∨ off+d ≤ k → ⟪b.fn k,p i⟫_ℝ = 0)
    (y : H) (orth : ∀ i, ⟪p i,y⟫_ℝ = 0) (k : ℕ) (lo : off ≤ k) (hi : k < off+d) :
    ⟪b.fn k,y⟫_ℝ = 0 := by
  let A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x j => ⟪b.fn (off + j.val),combine p x⟫_ℝ
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have sup (x : Fin d → ℝ) (j : ℕ) (hj : j < off ∨ off+d ≤ j) :
      ⟪b.fn j,combine p x⟫_ℝ = 0 := by
    rw [combine_apply,inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right,support i j hj,mul_zero]
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra ne
    have zero : combine p x = 0 := by
      apply b.coeff_ext
      intro j
      rw [inner_zero_right]
      by_cases h : j < off ∨ off+d ≤ j
      · exact sup x j h
      have e : ⟪b.fn (off+(j-off)),combine p x⟫_ℝ = 0 :=
        congrFun hx (⟨j-off,by omega⟩ : Fin d)
      rwa [show off+(j-off) = j by omega] at e
    have size_eq := g.norm nonneg x
    rw [zero,norm_zero] at size_eq
    exact (mul_pos (g.columns nonneg nz) (size_pos ne)).ne size_eq
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj
    (fun i => ⟪b.fn (off + i.val),b.fn k⟫_ℝ)
  have eq : combine p x = b.fn k := by
    apply b.coeff_ext
    intro j
    by_cases h : j < off ∨ off+d ≤ j
    · rw [sup x j h,b.orthogonal.inner_eq_zero (show j ≠ k by omega)]
    have e : ⟪b.fn (off+(j-off)),combine p x⟫_ℝ = ⟪b.fn (off+(j-off)),b.fn k⟫_ℝ :=
      congrFun hx (⟨j-off,by omega⟩ : Fin d)
    rwa [show off+(j-off) = j by omega] at e
  rw [← eq,combine_apply,sum_inner]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left,orth i,mul_zero]

#print axioms Spectrum.window_orthogonal
end
end Bolza.Quasi
