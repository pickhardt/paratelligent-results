import NineteenRigidity

/-! # The second spectral cluster

The four-mode family gives a parallel criterion for the second cluster.
The lower endpoint is separated from the first three indices by the
heat-trace count, independently of any splitting in the first cluster. -/
namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def UAction.project {p : Fin 4 → H} (a : UAction p) (P : H →ₗ[ℝ] H)
    (cA : ∀ u, P (a.A u) = a.A (P u))
    (cB : ∀ u, P (a.B u) = a.B (P u))
    (cR : ∀ u, P (a.R u) = a.R (P u)) :
    UAction (fun i => P (p i)) := by
  have inverse (u : H) : P (a.R.symm u) = a.R.symm (P u) := by
    apply a.R.injective
    rw [← cR,a.R.apply_symm_apply,a.R.apply_symm_apply]
  exact
    { A := a.A
      B := a.B
      R := a.R
      r := a.r
      c := a.c
      s := a.s
      a₀ := by rw [← cA,a.a₀]
      a₁ := by rw [← cA,a.a₁,map_neg]
      a₂ := by rw [← cA,a.a₂]
      a₃ := by rw [← cA,a.a₃,map_neg]
      nonzero := a.nonzero
      r₀ := by rw [← cR,← inverse,← map_add,a.r₀,map_smul]
      r₁ := by rw [← cR,← inverse,← map_add,a.r₁,map_smul]
      r₂ := by rw [← cR,← inverse,← map_add,a.r₂,map_smul]
      r₃ := by rw [← cR,← inverse,← map_add,a.r₃,map_smul]
      unit := a.unit
      nonzeroS := a.nonzeroS
      mirror := by rw [← cB,a.mirror,map_add,map_smul,map_smul] }

namespace Cluster
variable {lam : ℕ → ℝ} (s : Cluster lam)
include s

theorem second_rigidity (b : Spectrum H) {p : Fin 4 → H} (a : UAction p) (P : H →ₗ[ℝ] H)
    (cA : ∀ u, P (a.A u) = a.A (P u)) (cB : ∀ u, P (a.B u) = a.B (P u))
    (cR : ∀ u, P (a.R u) = a.R (P u)) (nz : ∃ i, P (p i) ≠ 0)
    (spec : ∀ x k, lam k ≠ lam 3 → ⟪b.fn (k+1),P x⟫_ℝ = 0)
    (zero : ∀ x, ⟪b.fn 0,P x⟫_ℝ = 0) :
    ∀ i, lam i = lam 3 ↔ 3 ≤ i ∧ i < 7 := by
  have early (i : ℕ) (hi : i < 3) : lam i ≠ lam 3 := by
    intro e
    have l := (s.first_iff i).mpr ((s.indices i).mpr hi)
    rw [e] at l
    exact (lt_irrefl (3:ℕ)) ((s.indices 3).mp ((s.first_iff 3).mp l))
  have h : lam 6 ≤ lam 3 := by
    by_contra! lt
    have support (u : H) (k : ℕ) (hk : k < 4 ∨ 4 + 3 ≤ k) :
        ⟪b.fn k,P u⟫_ℝ = 0 := by
      cases k with
      | zero => exact zero u
      | succ i =>
        apply spec
        rcases hk with lower | upper
        · exact early i (by omega)
        · exact (lt.trans_le (s.ordered (show 6 ≤ i by omega))).ne'
    have rank := b.projection_rank p P (a.project P cA cB cR).scalar (norm_nonneg _) nz 4 3 support
    omega
  intro i
  constructor
  · intro eq
    refine ⟨le_of_not_gt (fun hi => early i hi eq),?_⟩
    apply (s.seven i).mp
    apply (s.low i).mp
    rw [eq]
    exact (s.low 3).mpr ((s.seven 3).mpr (by decide))
  · rintro ⟨l,u⟩
    exact le_antisymm ((s.ordered (show i ≤ 6 by omega)).trans h) (s.ordered l)

#print axioms second_rigidity
end Cluster
end
end Bolza.Quasi
