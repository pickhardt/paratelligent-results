import MBRayleigh
import WQuartic

/-! # The variational bound from scalar modes

Use a finite sum of gradients, with the scalar Fourier coefficients as
multipliers. The squared norm of the residual measures the error in
the corresponding partial sum of the energy. No convergence of the
gradient expansion or regularity of the test beyond Green's law is used. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem residual_energy (v : ℕ → F) (l a : ℕ → ℝ) (d : F)
    (green : ∀ i j, ⟪v i,v j⟫ = if i = j then l i else 0)
    (weak : ∀ i, ⟪v i,d⟫ = l i * a i) (s : Finset ℕ) :
    ‖d - ∑ i ∈ s, a i • v i‖^2 + ∑ i ∈ s, l i * (a i)^2 = ‖d‖^2 := by
  let w := ∑ i ∈ s, a i • v i
  have h (i : ℕ) (hi : i ∈ s) : ⟪v i,w⟫ = l i * a i := by
    unfold w
    rw [inner_sum]
    simp only [real_inner_smul_right,green,mul_ite,mul_zero,sum_ite_eq,if_pos hi,mul_comm]
  have eq (y : F) (hy : ∀ i ∈ s, ⟪v i,y⟫ = l i * a i) :
      ⟪w,y⟫ = ∑ i ∈ s, l i * (a i)^2 := by
    unfold w
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_left,hy i hi]
    ring
  change ‖d - w‖^2 + _ = _
  rw [norm_sub_sq_real,real_inner_comm w d,eq d (fun i _ => weak i),
    ← real_inner_self_eq_norm_sq w,eq w h]
  ring

theorem spectral_gap (b : HilbertBasis ℕ ℝ E) (v : ℕ → F) (l : ℕ → ℝ) (p : ℝ)
    (_positive : 0 < p) (order : ∀ i, i ≠ 0 → p ≤ l i)
    (green : ∀ i j, ⟪v i,v j⟫ = if i = j then l i else 0)
    (f : E) (d : F) (mean : ⟪b 0,f⟫ = 0)
    (weak : ∀ i, ⟪v i,d⟫ = l i * ⟪b i,f⟫) :
    p * ‖f‖^2 ≤ ‖d‖^2 := by
  have h : HasSum (fun i => ⟪b i,f⟫^2) (‖f‖^2) := by
    rw [← real_inner_self_eq_norm_sq]
    apply (b.hasSum_inner_mul_inner f f).congr_fun
    intro i
    rw [real_inner_comm _ f,sq]
  apply le_of_tendsto (h.mul_left p)
  filter_upwards with s
  refine le_trans ?_ ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq
    (residual_energy v l (fun i => ⟪b i,f⟫) d green weak s))
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = 0
  · simp [hi,mean]
  · exact mul_le_mul_of_nonneg_right (order i hi) (sq_nonneg _)

/-- A nonzero constant test with vanishing gradient spans the zero mode.
The basis need not come with a chosen normalization of that mode. -/
theorem constant_test (b : HilbertBasis ℕ ℝ E) (l : ℕ → ℝ) (p : ℝ)
    (positive : 0 < p) (order : ∀ i, i ≠ 0 → p ≤ l i)
    (c f : E) (nz : c ≠ 0) (zero : ∀ i, l i * ⟪b i,c⟫ = 0)
    (mean : ⟪c,f⟫ = 0) : ⟪b 0,f⟫ = 0 := by
  have e : c = ⟪b 0,c⟫ • b 0 := by
    apply b.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
    by_cases hi : i = 0
    · simp [hi]
    rw [if_neg hi,mul_zero]
    exact (mul_eq_zero.mp (zero i)).resolve_left (positive.trans_le (order i hi)).ne'
  have h : ⟪b 0,c⟫ ≠ 0 := by
    intro z
    rw [z,zero_smul] at e
    exact nz e
  rw [e,real_inner_smul_left] at mean
  exact (mul_eq_zero.mp mean).resolve_left h

/-- The Green identities against the scalar modes determine the full
Gram matrix of their gradients, including the zero mode. -/
theorem modal_gram (b : HilbertBasis ℕ ℝ E) (v : ℕ → F) (l : ℕ → ℝ)
    (tests : ∀ i j, ⟪v i,v j⟫ = l i * ⟪b i,b j⟫) (i j : ℕ) :
    ⟪v i,v j⟫ = if i = j then l i else 0 := by
  rw [tests,orthonormal_iff_ite.mp b.orthonormal,mul_ite,mul_one,mul_zero]

#print axioms constant_test
#print axioms modal_gram
#print axioms residual_energy
#print axioms spectral_gap
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
