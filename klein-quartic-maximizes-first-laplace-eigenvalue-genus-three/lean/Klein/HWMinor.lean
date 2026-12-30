import GDPair
import HJTensor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Twelve independent twist directions

An explicit integer matrix is twice a left inverse of the selected
minor. The checked identity gives independence for the geometric
twist vectors by pairing with the length gradients. -/
namespace Klein.Core.WolpertData
open Darts Finset Klein.Stability.Symmetry
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

abbrev D := Fin 12
abbrev Space := Vec D

def pick (i : D) : ℕ := ([0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 15]: List ℕ).getD i.val 0

def invRows : List (List ℤ) := [
  [0, -2, 1, -2, -2, 1, -2, -2, -1, -2, 0, -1],
  [2, 0, 2, -1, -1, 2, -1, -2, 0, -2, 0, -1],
  [-1, -2, 0, -2, -1, 1, -2, -2, -2, -2, -1, -1],
  [2, 1, 2, 0, -1, 1, 0, -1, 0, -2, 0, -1],
  [2, 1, 1, 1, 0, 1, 0, 0, 0, -1, 0, -1],
  [-1, -2, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0],
  [2, 1, 2, 0, 0, 1, 0, 0, 0, -1, 0, 0],
  [2, 2, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0],
  [1, 0, 2, 0, 0, 1, 0, -1, 0, -1, -1, 0],
  [2, 2, 2, 2, 1, 1, 1, 0, 1, 0, 0, 1],
  [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1],
  [1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, 0]]

def W (i j : D) : ℤ := (invRows.getD i.val []).getD j.val 0

theorem small : ∀ i : D, pick i < 21 := by decide +kernel

def entry (i j : D) := ((List.finRange 12).map (fun k => W i k * cosineEntry (pick k) (pick j))).sum

private theorem check : ∀ i j : D, entry i j = if i=j then 2 else 0 := by decide +kernel

theorem verified (i j : D) : (∑ k, (W i k:ℝ)*(cosineEntry (pick k) (pick j):ℝ)) =
    if i=j then 2 else 0 := by
  have q : ∀ l : List D, (∑ k ∈ l.toFinset, (W i k:ℝ)*(cosineEntry (pick k) (pick j):ℝ)) =
      ((∑ k ∈ l.toFinset, W i k * cosineEntry (pick k) (pick j)):ℤ) := by
    intro l
    push_cast
    rfl
  have h := q (List.finRange 12)
  have r := check i j
  unfold entry at r
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at r
  rw [List.toFinset_finRange,r] at h
  simpa using h

def expand (Z : ℕ → Space) : Space →ₗ[ℝ] Space where
  toFun x := combo x (fun i => Z (pick i))
  map_add' := by
    intro x y
    funext i
    simp [combo,add_mul,sum_add_distrib]
  map_smul' := by
    intro c v
    funext i
    simp [combo,mul_sum,mul_assoc]

variable {G Z : ℕ → Space} {b : ℝ}
theorem spanning (nz : b ≠ 0)
    (law : ∀ i ∈ range 21, ∀ j ∈ range 21, dot (G i) (Z j) = b*(cosineEntry i j:ℝ)) :
    Function.Surjective (expand Z) := by
  have read (x : Space) (i : D) :
      ∑ k, (W i k:ℝ)*dot (expand Z x) (G (pick k)) = 2*b*x i := by
    change (∑ k, (W i k:ℝ)*dot (combo x (fun j => Z (pick j))) (G (pick k))) = _
    simp only [dot_combo,mul_sum]
    rw [sum_comm]
    have e (j : D) :
        (∑ k, (W i k:ℝ)*(x j * dot (Z (pick j)) (G (pick k)))) =
        x j*b*(if i=j then 2 else 0) := by
      rw [← verified,mul_sum]
      apply sum_congr rfl
      intro k _
      rw [dot_symm,law _ (mem_range.mpr (small k)) _ (mem_range.mpr (small j))]
      ring
    simp only [e]
    simp
    ring
  apply LinearMap.surjective_of_injective
  intro x y h
  funext i
  have k := read x i
  rw [h, read] at k
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) nz) k.symm

#print axioms spanning
end
end Klein.Core.WolpertData
