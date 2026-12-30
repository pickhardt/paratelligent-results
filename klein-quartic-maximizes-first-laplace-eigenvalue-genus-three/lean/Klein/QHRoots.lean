import QINormal
import Mathlib.Algebra.Polynomial.Roots

/-! Fibers over a fixed parameter of the flex locus are bounded by
the degree of a monic polynomial. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Finset Polynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

def seventhRoots (c : ℂ) : Finset ℂ := (X^7 - C c).roots.toFinset

theorem seventh_mem {x c : ℂ} (e : x^7 = c) : x ∈ seventhRoots c := by
  have hn : X^7 - C c ≠ 0 := by
    intro he
    have h : (X^7 - C c).natDegree = 7 := natDegree_X_pow_sub_C
    rw [he,natDegree_zero] at h
    contradiction
  rw [seventhRoots,Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
  simp [e]

theorem seventh_card (c : ℂ) : (seventhRoots c).card ≤ 7 := by
  exact le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _)
    (le_of_eq natDegree_X_pow_sub_C))

theorem seven_bound (T : Type) [Fintype T] (f : T → ℂ) (inj : Function.Injective f)
    (h : ∀ i, f i ^ 7 = 1) : Fintype.card T ≤ 7 := by
  rw [← Finset.card_univ]
  exact le_trans (Finset.card_le_card_of_injOn f (fun i _ => seventh_mem (h i))
    inj.injOn) (seventh_card 1)

end
end Klein.Stability.Tiles.Triangulation
