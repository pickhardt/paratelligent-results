import EighteenModes
import Mathlib.Tactic.FinCases

/-! # The three raw Gram matrices from symmetry

Use a quarter turn on each planar summand and an isometry
mixing one component in each summand. For the four-dimensional
family the two different eigenvalues of R + R⁻¹ separate the planes.
These actions are needed only on the unglued fields. -/
namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem cycle_pair (A : K ≃ₗᵢ[ℝ] K) {x y : K} (h : A x = y) (g : A y = -x) :
    ‖x‖ = ‖y‖ ∧ ⟪x,y⟫_ℝ = 0 := by
  have i := A.inner_map_map x y
  rw [h,g,inner_neg_right,real_inner_comm x y] at i
  exact ⟨by rw [← h,A.norm_map],by linarith⟩

private theorem mix (A : K ≃ₗᵢ[ℝ] K) {x y : K} {c s : ℝ} (ne : s ≠ 0)
    (unit : c^2+s^2 = 1) (act : A x = c • x + s • y) (o : ⟪x,y⟫_ℝ = 0) :
    ‖x‖ = ‖y‖ := by
  have i := A.inner_map_map x x
  rw [act] at i
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm x y,o,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at i
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply mul_left_cancel₀ (pow_ne_zero 2 ne)
  linarith only [i,congrArg (fun a => a*‖x‖^2) unit]

private theorem separate (A : K ≃ₗᵢ[ℝ] K) {x y : K} {r : ℝ} (ne : r ≠ 0)
    (h : A x + A.symm x = r • x) (g : A y + A.symm y = (-r) • y) :
    ⟪x,y⟫_ℝ = 0 := by
  have i : ⟪A x + A.symm x,y⟫_ℝ = ⟪x,A y + A.symm y⟫_ℝ := by
    rw [inner_add_left,inner_add_right,A.inner_map_eq_flip,A.symm.inner_map_eq_flip,
      LinearIsometryEquiv.symm_symm,add_comm]
  rw [h,g,real_inner_smul_left,real_inner_smul_right] at i
  exact (mul_eq_zero.mp (show r * ⟪x,y⟫_ℝ = 0 by linarith)).resolve_left ne

/-- A quarter turn (or inverse) and the circular mirror on T. -/
structure TAction (p : Fin 3 → K) where
  A : K ≃ₗᵢ[ℝ] K
  B : K ≃ₗᵢ[ℝ] K
  a₀ : A (p 0) = p 1
  a₁ : A (p 1) = -p 0
  a₂ : A (p 2) = p 2
  b₀ : B (p 0) = -p 2

/-- Two distinct frequencies, 1 and 3 modulo 8. -/
structure UAction (p : Fin 4 → K) where
  A : K ≃ₗᵢ[ℝ] K
  B : K ≃ₗᵢ[ℝ] K
  R : K ≃ₗᵢ[ℝ] K
  r : ℝ
  c : ℝ
  s : ℝ
  a₀ : A (p 0) = p 1
  a₁ : A (p 1) = -p 0
  a₂ : A (p 3) = p 2
  a₃ : A (p 2) = -p 3
  nonzero : r ≠ 0
  r₀ : R (p 0) + R.symm (p 0) = r • p 0
  r₁ : R (p 1) + R.symm (p 1) = r • p 1
  r₂ : R (p 2) + R.symm (p 2) = (-r) • p 2
  r₃ : R (p 3) + R.symm (p 3) = (-r) • p 3
  unit : c^2 + s^2 = 1
  nonzeroS : s ≠ 0
  mirror : B (p 0) = c • p 0 + s • p 2

structure EAction (p : Fin 2 → K) where
  A : K ≃ₗᵢ[ℝ] K
  B : K ≃ₗᵢ[ℝ] K
  c : ℝ
  s : ℝ
  a₀ : A (p 0) = p 0
  a₁ : A (p 1) = -p 1
  unit : c^2 + s^2 = 1
  nonzero : s ≠ 0
  mirror : B (p 0) = c • p 0 + s • p 1

theorem TAction.scalar {p : Fin 3 → K} (t : TAction p) :
    RawGram p ‖p 0‖ := by
  obtain ⟨n,h⟩ := cycle_pair t.A t.a₀ t.a₁
  have l := t.B.norm_map (p 0)
  rw [t.b₀,norm_neg] at l
  have i := t.A.inner_map_map (p 0) (p 2)
  have j := t.A.inner_map_map (p 1) (p 2)
  rw [t.a₀,t.a₂] at i
  rw [t.a₁,t.a₂,inner_neg_left] at j
  have g : ⟪p 0,p 2⟫_ℝ = 0 := by linarith only [i,j]
  have k := i.trans g
  have h' := (real_inner_comm (p 0) (p 1)).trans h
  have g' := (real_inner_comm (p 0) (p 2)).trans g
  have k' := (real_inner_comm (p 1) (p 2)).trans k
  intro a b
  fin_cases a <;> fin_cases b
  · change ⟪p 0,p 0⟫_ℝ = ‖p 0‖^2
    rw [real_inner_self_eq_norm_sq]
  · exact h
  · exact g
  · exact h'
  · change ⟪p 1,p 1⟫_ℝ = ‖p 0‖^2
    rw [real_inner_self_eq_norm_sq,← n]
  · exact k
  · exact g'
  · exact k'
  · change ⟪p 2,p 2⟫_ℝ = ‖p 0‖^2
    rw [real_inner_self_eq_norm_sq,l]

theorem EAction.scalar {p : Fin 2 → K} (t : EAction p) :
    RawGram p ‖p 0‖ := by
  have i := t.A.inner_map_map (p 0) (p 1)
  rw [t.a₀,t.a₁,inner_neg_right] at i
  have h : ⟪p 0,p 1⟫_ℝ = 0 := by linarith only [i]
  have h' := (real_inner_comm (p 0) (p 1)).trans h
  have n := mix t.B t.nonzero t.unit t.mirror h
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [real_inner_self_eq_norm_sq,← n,h,h']

theorem UAction.scalar {p : Fin 4 → K} (t : UAction p) :
    RawGram p ‖p 0‖ := by
  obtain ⟨n,h⟩ := cycle_pair t.A t.a₀ t.a₁
  obtain ⟨l,k⟩ := cycle_pair t.A t.a₂ t.a₃
  have a := separate t.R t.nonzero t.r₀ t.r₂
  have b := separate t.R t.nonzero t.r₀ t.r₃
  have c := separate t.R t.nonzero t.r₁ t.r₂
  have d := separate t.R t.nonzero t.r₁ t.r₃
  have h' := (real_inner_comm (p 0) (p 1)).trans h
  have k' := (real_inner_comm (p 3) (p 2)).trans k
  have a' := (real_inner_comm (p 0) (p 2)).trans a
  have b' := (real_inner_comm (p 0) (p 3)).trans b
  have c' := (real_inner_comm (p 1) (p 2)).trans c
  have d' := (real_inner_comm (p 1) (p 3)).trans d
  have m := mix t.B t.nonzeroS t.unit t.mirror a
  intro x y
  fin_cases x <;> fin_cases y
  · change ⟪p 0,p 0⟫_ℝ = ‖p 0‖^2
    rw [real_inner_self_eq_norm_sq]
  · exact h
  · exact a
  · exact b
  · exact h'
  · change ⟪p 1,p 1⟫_ℝ = ‖p 0‖^2
    rw [real_inner_self_eq_norm_sq,← n]
  · exact c
  · exact d
  · exact a'
  · exact c'
  · change ⟪p 2,p 2⟫_ℝ = ‖p 0‖^2
    rw [real_inner_self_eq_norm_sq,← m]
  · exact k'
  · exact b'
  · exact d'
  · exact k
  · change ⟪p 3,p 3⟫_ℝ = ‖p 0‖^2
    rw [real_inner_self_eq_norm_sq,l,← m]

end
end Bolza.Quasi

namespace Bolza.Quasi
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

attribute [local instance] Model.meas Model.finite Model.normed Model.ips

private theorem trace {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {d : ℕ} {p : Fin d → K} {N : ℝ} (g : RawGram p N) :
    (∑ i, ‖p i‖^2) = d*N^2 := by
  have h (i : Fin d) : ‖p i‖^2 = N^2 := by
    rw [← real_inner_self_eq_norm_sq,g i i,if_pos rfl]
  simp [h]

structure Symmetry (lam : ℕ → ℝ) where
  t : Triple lam
  T : TAction t.T.p
  U : UAction t.U.p
  E : EAction t.E.p
  normT : (∑ i, ‖t.T.p i‖^2) = Cub.I 0
  normU : (∑ i, ‖t.U.p i‖^2) = Cub.I 2
  normE : (∑ i, ‖t.E.p i‖^2) = Cub.I 3

/-- Pass Cub.I0.1, Cub.I2.1 and Cub.I3.1 for the three numerical inputs. -/
theorem Symmetry.bands {lam : ℕ → ℝ} (s : Symmetry lam)
    (f : 0.46147 ≤ Cub.I 0) (u : 0.17268 ≤ Cub.I 2) (h : 1.38106 ≤ Cub.I 3) :
    Bands lam := by
  refine ⟨s.t,_,_,_,s.T.scalar,s.U.scalar,s.E.scalar,?_,?_,?_⟩
  · have k := (trace s.T.scalar).symm.trans s.normT
    norm_num at k
    nlinarith only [k,f,norm_nonneg (s.t.T.p 0)]
  · have k := (trace s.U.scalar).symm.trans s.normU
    norm_num at k
    nlinarith only [k,u,norm_nonneg (s.t.U.p 0)]
  · have k := (trace s.E.scalar).symm.trans s.normE
    norm_num at k
    nlinarith only [k,h,norm_nonneg (s.t.E.p 0)]

#print axioms Symmetry.bands
end
end Bolza.Quasi
