import QHRoots

/-! At most three coordinate points, and at most seven points for
each root of the cubic in the ratio of consecutive monomials. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Finset Polynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

namespace Flexes

def cubic : ℂ[X] := X^3 - C 5 * X^2 - C 8 * X - C 1

theorem degree : cubic.natDegree = 3 := by
  have h₅ : (C (5:ℂ) * X^2).natDegree < 3 :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow];decide)
  have h₈ : (C (8:ℂ) * X).natDegree < 3 :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X];decide)
  have e : (X^3 - C (5:ℂ) * X^2).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact h₅),
      natDegree_X_pow]
  have f : (X^3 - C (5:ℂ) * X^2 - C 8 * X).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [e];exact h₈),e]
  rw [cubic,natDegree_sub_eq_left_of_natDegree_lt (by rw [f,natDegree_C];decide),f]

def parameters := cubic.roots.toFinset

theorem param_mem {u : ℂ} (h : u^3-5*u^2-8*u-1=0) : u ∈ parameters := by
  have e : cubic ≠ 0 := by
    intro h'
    have v := degree
    rw [h',natDegree_zero] at v
    contradiction
  rw [parameters,Multiset.mem_toFinset,mem_roots e,IsRoot.def]
  simpa [cubic] using h

theorem param_card : parameters.card ≤ 3 :=
  le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) degree.le)

def vertices : Finset Triple :=
  (Finset.univ : Finset (Fin 3)).image (fun i j => if j=i then 1 else 0)

def fiber (u : ℂ) : Finset Triple :=
  (seventhRoots (-1 / (u^2*(u+1)))).image (fun y => ![1,y,1/(y^2*u)])

def candidates := vertices ∪ parameters.biUnion fiber

theorem count : candidates.card ≤ 24 := by
  have hv : vertices.card ≤ 3 := le_trans card_image_le (by simp)
  have hf (u : ℂ) : (fiber u).card ≤ 7 := le_trans card_image_le (seventh_card _)
  have ht : (parameters.biUnion fiber).card ≤ parameters.card • (7:ℕ) :=
    le_trans card_biUnion_le (sum_le_card_nsmul _ _ _ (fun u _ => hf u))
  have g := param_card
  rw [smul_eq_mul] at ht
  refine le_trans (card_union_le _ _) ?_
  omega

end Flexes
end
end Klein.Stability.Tiles.Triangulation
