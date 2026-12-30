import NineteenProject
import NineteenRigidityU

/-! # Multiplicity from one nonzero Fourier coefficient

Commutation and support of the exact spectral projections follow from
the matrix coefficients of the symmetries. For each family it suffices
to detect a single raw component against the lowest vector of its band. -/

namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {lam : ℕ → ℝ}

def Spectrum.Block (b : Spectrum H) (lam : ℕ → ℝ) (A : H ≃ₗᵢ[ℝ] H) :=
  ∀ i j, withZero lam i ≠ withZero lam j → ⟪b.fn i,A (b.fn j)⟫_ℝ = 0

namespace Cluster
variable (s : Cluster lam)
include s

theorem triple_of_overlap (b : Spectrum H) {p : Fin 3 → H} (a : TAction p)
    (hA : b.Block lam a.A) (hB : b.Block lam a.B)
    (nz : ∃ i, ⟪b.fn 1,p i⟫_ℝ ≠ 0) : ∀ i, lam i = lam 0 ↔ i < 3 := by
  apply s.first_multiplicity
  refine s.rigidity b a (firstP lam b) (s.commute b a.A hA) (s.commute b a.B hB) ?_ ?_ ?_
  · obtain ⟨i,hi⟩ := nz
    refine ⟨i,fun z => hi ?_⟩
    have e := s.first_coeff b (p i) 1
    rw [if_pos (show withZero lam 1 = lam 0 from rfl),z,inner_zero_right] at e
    exact e.symm
  · intro x k h
    rw [s.first_coeff,if_neg (show withZero lam (k+1) ≠ lam 0 from h)]
  · intro x
    rw [firstP,b.select_coeff,if_neg (show 0 ∉ firstSet lam by simp [firstSet])]

theorem quartet_of_overlap (b : Spectrum H) {p : Fin 4 → H} (a : UAction p)
    (hA : b.Block lam a.A) (hB : b.Block lam a.B) (hR : b.Block lam a.R)
    (nz : ∃ i, ⟪b.fn 4,p i⟫_ℝ ≠ 0) : ∀ i, lam i = lam 3 ↔ 3 ≤ i ∧ i < 7 := by
  refine s.second_rigidity b a (secondP lam b) (s.commute_second b a.A hA)
    (s.commute_second b a.B hB) (s.commute_second b a.R hR) ?_ ?_ ?_
  · obtain ⟨i,hi⟩ := nz
    refine ⟨i,fun z => hi ?_⟩
    have e := s.second_coeff b (p i) 4
    rw [if_pos (show withZero lam 4 = lam 3 from rfl),z,inner_zero_right] at e
    exact e.symm
  · intro x k h
    rw [s.second_coeff,if_neg (show withZero lam (k+1) ≠ lam 3 from h)]
  · intro x
    rw [secondP,b.select_coeff,if_neg (show 0 ∉ secondSet lam by simp [secondSet])]

#print axioms triple_of_overlap
#print axioms quartet_of_overlap
end Cluster
end
end Bolza.Quasi
