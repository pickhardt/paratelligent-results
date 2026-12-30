import GSEntries

/-! # The traceless Hermitian coordinate space

Choose an isometry from the eight real coordinates into the traceless
Hermitian operators on the three-dimensional holomorphic space. The
crossing identities are stated in an arbitrary orthonormal basis of that
space. Diagonalization, the projection onto a prescribed unit direction
and the Frobenius identity are consequences. -/
namespace Klein
open Moments Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Moments
abbrev U := EuclideanSpace ℂ (Fin 3)
abbrev Basis3 := OrthonormalBasis (Fin 3) ℂ U

structure Coordinates where
  X : V → U →ₗ[ℂ] U
  hermitian : ∀ v, (X v).IsSymmetric
  trace : ∀ (b : Basis3) v, ∑ i, RCLike.re ⟪b i,X v (b i)⟫_ℂ = 0
  pairing : ∀ (b : Basis3) v w,
    ⟪v,w⟫_ℝ = ∑ i, RCLike.re ⟪X v (b i), X w (b i)⟫_ℂ

namespace Coordinates
variable (S : Coordinates) (b : Basis3)

def diag (v : V) (i : Fin 3) : ℝ := RCLike.re ⟪b i,S.X v (b i)⟫_ℂ

def mag (v : V) (i j : Fin 3) : ℝ := ‖⟪b i,S.X v (b j)⟫_ℂ‖

theorem conj_entry (v : V) (i j : Fin 3) :
    conj ⟪b i,S.X v (b j)⟫_ℂ = ⟪b j,S.X v (b i)⟫_ℂ := by
  rw [inner_conj_symm,S.hermitian v]

theorem sym (v : V) (i j : Fin 3) : S.mag b v i j = S.mag b v j i := by
  unfold mag
  rw [← S.conj_entry b v i j,Complex.norm_conj]

theorem mag_diag (v : V) (i : Fin 3) : S.mag b v i i ^ 2 = S.diag b v i ^ 2 := by
  have h := Complex.conj_eq_iff_re.mp (S.conj_entry b v i i)
  unfold mag diag
  rw [← h, Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.re_to_complex,
    Complex.ofReal_re]

theorem frobenius (v : V) (q : ℝ) :
    ‖v‖^2 + 3*q^2 =
      (q+S.diag b v 0)^2 + (q+S.diag b v 1)^2 + (q+S.diag b v 2)^2 +
      2*(S.mag b v 0 1^2 + S.mag b v 0 2^2 + S.mag b v 1 2^2) := by
  have h : ‖v‖^2 = ∑ j, ∑ i, S.mag b v i j^2 := by
    rw [← real_inner_self_eq_norm_sq,S.pairing b]
    exact sum_congr rfl fun j _ => (inner_self_eq_norm_sq _).trans
      (b.sum_sq_norm_inner (S.X v (b j))).symm
  have t : ∑ i, S.diag b v i = 0 := S.trace b v
  simp only [Fin.sum_univ_three,S.mag_diag] at h t
  rw [S.sym b v 1 0,S.sym b v 2 0,S.sym b v 2 1] at h
  rw [h]
  linear_combination -2*q*t

theorem diagonalize (v : V) (hv : ‖v‖ = 1) :
    ∃ (b : Basis3) (x : Fin 3 → ℝ), (∑ i, x i) = 0 ∧ (∑ i, x i^2) = 1 ∧
      ∀ (w : V) (q : ℝ), (∑ i, x i * (q + S.diag b w i)) = ⟪v,w⟫_ℝ := by
  let T := S.hermitian v
  have n : Module.finrank ℂ U = 3 := by simp [U]
  let e := T.eigenvectorBasis n
  let x := T.eigenvalues n
  have eig (i : Fin 3) : S.X v (e i) = (x i : ℂ) • e i :=
    T.apply_eigenvectorBasis n i
  have d (i : Fin 3) : S.diag e v i = x i := by
    unfold diag
    rw [eig,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.1 i]
    simp
  have c (w : V) : ⟪v,w⟫_ℝ = ∑ i, x i * S.diag e w i := by
    rw [S.pairing e]
    apply sum_congr rfl
    intro i _
    rw [eig,inner_smul_left,Complex.conj_ofReal]
    exact RCLike.re_ofReal_mul _ _
  have t : ∑ i, x i = 0 := by
    simp only [← d]
    exact S.trace e v
  refine ⟨e,x,t,?_,?_⟩
  · simpa only [real_inner_self_eq_norm_sq,hv,d,← sq,one_pow] using (c v).symm
  · intro w q
    simp only [mul_add,sum_add_distrib,← sum_mul,t,zero_mul,zero_add,c w]

def density (q : ℕ → ℝ) (E : ℕ → V) (i : Fin 3) (n : ℕ) := q n + S.diag b (E n) i
end Coordinates

/-- Nine real identities in a single holomorphic orthonormal basis. -/
structure MatrixCrossing (lam q : ℕ → ℝ) (E : ℕ → V) (S : Coordinates) (b : Basis3) where
  pair : ∀ i : ℕ, i < 20 →
    Pairing lam (S.density b q E 0) (S.density b q E 1) (S.density b q E 2) i
  off : ∀ i : ℕ, ∀ hi : i < 20,
    HasSum (fun n => extraction i (lam n) * S.mag b (E n) 0 1^2)
      ((-1:ℝ)^i*(pair i hi).a^2) ∧
    HasSum (fun n => extraction i (lam n) * S.mag b (E n) 0 2^2)
      ((-1:ℝ)^i*(pair i hi).b^2) ∧
    HasSum (fun n => extraction i (lam n) * S.mag b (E n) 1 2^2)
      ((-1:ℝ)^i*(pair i hi).c^2)
end Moments

structure HermitianCrossing (lam : ℕ → ℝ) where
  q : ℕ → ℝ
  E : ℕ → V
  S : Coordinates
  matrices : ∀ b : Basis3, MatrixCrossing lam q E S b

def HermitianCrossing.entries {lam : ℕ → ℝ} (a : HermitianCrossing lam) : EntryCrossing lam := by
  refine ⟨a.q,a.E,?_⟩
  intro v hv
  let e := a.S.diagonalize v hv
  let b := e.choose
  let x := e.choose_spec.choose
  have h : (∑ i, x i) = 0 ∧ (∑ i, x i^2) = 1 ∧
      ∀ (w : V) (q : ℝ), (∑ i, x i * (q + a.S.diag b w i)) = ⟪v,w⟫_ℝ :=
    e.choose_spec.choose_spec
  simp only [Fin.sum_univ_three] at h
  refine ⟨x 0,x 1,x 2,h.1,h.2.1,
    a.S.density b a.q a.E 0,a.S.density b a.q a.E 1,a.S.density b a.q a.E 2,
    ?_,fun n => h.2.2 (a.E n) (a.q n),(a.matrices b).pair,
    (fun n => a.S.mag b (a.E n) 0 1),(fun n => a.S.mag b (a.E n) 0 2),
    (fun n => a.S.mag b (a.E n) 1 2), fun n => a.S.frobenius b (a.E n) (a.q n),
    (a.matrices b).off⟩
  intro n
  have tr : ∑ i, a.S.diag b (a.E n) i = 0 := a.S.trace b (a.E n)
  rw [Fin.sum_univ_three] at tr
  unfold Coordinates.density
  linarith only [tr]

#print axioms HermitianCrossing.entries
end
end Klein
