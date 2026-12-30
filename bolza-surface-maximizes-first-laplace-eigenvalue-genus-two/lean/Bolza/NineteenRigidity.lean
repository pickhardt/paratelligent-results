import EighteenModesGram
import NineteenCluster

/-! # Multiplicity of the lowest eigenvalue from the symmetries of the raw triple

If an equivariant projection onto the lowest eigenspace survives on even
one component, its three projected components have nonsingular scalar
Gram matrix. A smaller eigenspace would give an injection from three
coefficients into two. This argument uses neither spectral perturbation
theory nor a multiplicity assumption. -/
namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 11000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def TAction.project {p : Fin 3 → H} (a : TAction p) (P : H →ₗ[ℝ] H)
    (cA : ∀ u, P (a.A u) = a.A (P u))
    (cB : ∀ u, P (a.B u) = a.B (P u)) :
    TAction (fun i => P (p i)) where
  A := a.A
  B := a.B
  a₀ := by rw [← cA,a.a₀]
  a₁ := by rw [← cA,a.a₁,map_neg]
  a₂ := by rw [← cA,a.a₂]
  b₀ := by rw [← cB,a.b₀,map_neg]

theorem RawGram.columns {d : ℕ} {p : Fin d → H} {N : ℝ} (gram : RawGram p N)
    (nonneg : 0 ≤ N) (nz : ∃ i, p i ≠ 0) : 0 < N := by
  obtain ⟨i,h⟩ := nz
  have e := gram i i
  rw [if_pos rfl,real_inner_self_eq_norm_sq] at e
  exact (sq_eq_sq₀ (norm_nonneg _) nonneg).mp e ▸ norm_pos_iff.mpr h

/-- Count the available coordinates of the full spectrum. The offset may
skip the constant eigenfunction and any earlier eigenspaces. -/
theorem Spectrum.projection_rank (b : Spectrum H) {d : ℕ}
    (p : Fin d → H) (P : H →ₗ[ℝ] H) {N : ℝ}
    (gram : RawGram (fun i => P (p i)) N) (nonneg : 0 ≤ N) (nz : ∃ i, P (p i) ≠ 0)
    (offset width : ℕ)
    (support : ∀ u k, k < offset ∨ offset + width ≤ k → ⟪b.fn k,P u⟫_ℝ = 0) :
    d ≤ width := by
  have hn := gram.columns nonneg nz
  let A : (Fin d → ℝ) →ₗ[ℝ] (Fin width → ℝ) :=
    { toFun := fun x i => ⟪b.fn (offset + i.val),P (combine p x)⟫_ℝ
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra ne
    have vanish (k : ℕ) : ⟪b.fn k,P (combine p x)⟫_ℝ = 0 := by
      by_cases h : k < offset ∨ offset + width ≤ k
      · exact support _ _ h
      have e : ⟪b.fn (offset + (k - offset)),P (combine p x)⟫_ℝ = 0 :=
        congrFun hx (⟨k-offset,by omega⟩ : Fin width)
      rwa [show offset + (k - offset) = k by omega] at e
    have zero : P (combine p x) = 0 := by
      have u := b.complete (P (combine p x))
      simp only [vanish,zero_smul] at u
      exact u.unique hasSum_zero
    have id : combine (fun i => P (p i)) x = P (combine p x) := by
      simp only [combine_apply,map_sum,map_smul]
    have total := gram.norm nonneg x
    rw [id,zero,norm_zero] at total
    exact (mul_pos hn (size_pos ne)).ne total
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi,Fintype.card_fin] using h

namespace Cluster
variable {lam : ℕ → ℝ} (s : Cluster lam)
include s

theorem rigidity (b : Spectrum H) {p : Fin 3 → H} (a : TAction p) (P : H →ₗ[ℝ] H)
    (cA : ∀ u, P (a.A u) = a.A (P u)) (cB : ∀ u, P (a.B u) = a.B (P u))
    (nz : ∃ i, P (p i) ≠ 0)
    (spec : ∀ x k, lam k ≠ lam 0 → ⟪b.fn (k+1),P x⟫_ℝ = 0)
    (zero : ∀ x, ⟪b.fn 0,P x⟫_ℝ = 0) :
    lam 1 = lam 0 ∧ lam 2 = lam 0 := by
  have h : lam 2 ≤ lam 0 := by
    by_contra! lt
    have support (u : H) (k : ℕ) (hk : k < 1 ∨ 1 + 2 ≤ k) :
        ⟪b.fn k,P u⟫_ℝ = 0 := by
      cases k with
      | zero => exact zero u
      | succ i => exact spec u i (lt.trans_le (s.ordered (show 2 ≤ i by omega))).ne'
    have rank := b.projection_rank p P (a.project P cA cB).scalar (norm_nonneg _) nz 1 2 support
    omega
  exact ⟨le_antisymm ((s.ordered (by decide : 1 ≤ 2)).trans h) (s.ordered (by decide)),
    le_antisymm h (s.ordered (by decide))⟩

theorem first_multiplicity (eq : lam 1 = lam 0 ∧ lam 2 = lam 0) (i : ℕ) :
    lam i = lam 0 ↔ i < 3 := by
  constructor
  · intro e
    apply (s.indices i).mp
    apply (s.first_iff i).mp
    rw [e]
    exact (s.first_iff 0).mpr ((s.indices 0).mpr (by decide))
  · intro hi
    exact le_antisymm ((s.ordered (show i ≤ 2 by omega)).trans eq.2.le)
      (s.ordered (Nat.zero_le i))

#print axioms rigidity
#print axioms first_multiplicity
end Cluster
end
end Bolza.Quasi
