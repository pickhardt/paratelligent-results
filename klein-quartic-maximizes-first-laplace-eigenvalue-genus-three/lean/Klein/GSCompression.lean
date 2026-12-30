import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Diagonalizing the finite spectral compression

Write the eight traceless coefficients at spectral index i as a vector E i.
For arbitrary real weights on the initial N indices, the compression to
these indices has a real symmetric Gram operator. Diagonalize it before
taking the eight moments. The total squared coefficients are basis-free. -/
namespace Klein.Moments
open Finset
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

abbrev V := EuclideanSpace ℝ (Fin 8)
abbrev Basis8 := OrthonormalBasis (Fin 8) ℝ V

def gram (E : ℕ → V) (a : ℕ → ℝ) (N : ℕ) : V →ₗ[ℝ] V where
  toFun v := ∑ i ∈ range N, (a i * ⟪E i,v⟫_ℝ) • E i
  map_add' v w := by simp only [inner_add_right,mul_add,add_smul,sum_add_distrib]
  map_smul' r v := by
    simp only [real_inner_smul_right,RingHom.id_apply,smul_sum,smul_smul]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem gram_apply (E : ℕ → V) (a : ℕ → ℝ) (N : ℕ) (v w : V) :
    ⟪gram E a N v,w⟫_ℝ =
      ∑ i ∈ range N, a i * ⟪v,E i⟫_ℝ * ⟪w,E i⟫_ℝ := by
  change ⟪∑ i ∈ range N, (a i * ⟪E i,v⟫_ℝ) • E i,w⟫_ℝ = _
  rw [sum_inner]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_left,real_inner_comm v,real_inner_comm w]

theorem gram_symmetric (E : ℕ → V) (a : ℕ → ℝ) (N : ℕ) :
    (gram E a N).IsSymmetric := by
  intro v w
  rw [real_inner_comm _ v, gram_apply, gram_apply]
  exact sum_congr rfl fun i _ => by ring

def idx (j : ℕ) : Fin 8 := ⟨j%8,by omega⟩

@[simp] theorem idx_coe (j : Fin 8) : idx j.val = j := by
  ext
  exact Nat.mod_eq_of_lt j.isLt

def coordinates (b : Basis8) (x : V) (j : ℕ) := ⟪b (idx j),x⟫_ℝ

theorem coordinates_sum (b : Basis8) (x : V) :
    ∑ j ∈ range 8, coordinates b x j ^ 2 = ‖x‖^2 := by
  rw [sum_range]
  simpa only [coordinates,idx_coe,Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner x

theorem diagonalize (E : ℕ → V) (a : ℕ → ℝ) (N : ℕ) :
    ∃ b : Basis8, ∀ j ∈ range 8, ∀ k ∈ range 8, k ≠ j →
      ∑ i ∈ range N, a i * coordinates b (E i) j * coordinates b (E i) k = 0 := by
  have hs := gram_symmetric E a N
  have hn : Module.finrank ℝ V = 8 := by simp [V]
  let b := hs.eigenvectorBasis hn
  refine ⟨b,fun j hj k hk ne => ?_⟩
  have nj : idx j ≠ idx k := by
    intro h
    apply ne
    have e := congrArg Fin.val h.symm
    simpa only [idx,Nat.mod_eq_of_lt (mem_range.mp hj),Nat.mod_eq_of_lt (mem_range.mp hk)] using e
  change ∑ i ∈ range N, a i * ⟪b (idx j),E i⟫_ℝ * ⟪b (idx k),E i⟫_ℝ = 0
  rw [← gram_apply, hs.apply_eigenvectorBasis hn, real_inner_smul_left, b.inner_eq_zero nj,mul_zero]

#print axioms diagonalize
end
end Klein.Moments
