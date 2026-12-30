import HHSurface
import MarkRigidity
/-! # Recovering pants from a cut of multiplicity six

Saturation in the boundary count forces genus zero and three circles
for each component. Before erasing boundary multiplicities we rule out
loops using parity of integral intersections with each component.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open Mark

private theorem budget (r : List Piece) (h : ∀ a ∈ r, 3 ≤ 2*a.genus+a.cuffs.length) :
    (r.map Piece.cuffs).flatten.length ≤ 3*((r.map Piece.info).map deficit).sum ∧
    ((r.map Piece.cuffs).flatten.length = 3*((r.map Piece.info).map deficit).sum →
      ((r.map Piece.info).map deficit).sum = r.length ∧
        ∀ a ∈ r, a.genus = 0 ∧ a.cuffs.length = 3) := by
  induction r with
  | nil => simp
  | cons p r ih =>
    obtain ⟨lo,eq⟩ := ih (fun a ha => h a (List.mem_cons_of_mem p ha))
    have k := h p (by simp)
    have u : deficit p.info = 2*p.genus+p.cuffs.length-2 := rfl
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.sum_cons,
      List.length_cons,u]
    refine ⟨by omega,fun sat => ?_⟩
    obtain ⟨n,all⟩ := eq (by omega)
    refine ⟨by omega,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact all _ ha

namespace Pieces
variable {v : ℕ → Coordinates} {rank : ℕ → ℕ} {c g q : L} (p : Pieces v rank c)

theorem pants (len : c.length = 6) : p.rows.length = 4 ∧
    ∀ a ∈ p.rows, a.genus = 0 ∧ a.cuffs.length = 3 := by
  have b := p.circles.length_eq
  rw [List.length_append,len] at b
  obtain ⟨e,h⟩ := (budget p.rows p.stable).2 (by rw [b,p.euler])
  exact ⟨e.symm.trans p.euler,h⟩

theorem support {a : Piece} (ha : a ∈ p.rows) : a.cuffs ⊆ c := by
  intro i hi
  have h : i ∈ (p.rows.map Piece.cuffs).flatten := List.mem_flatten.mpr
    ⟨a.cuffs,List.mem_map_of_mem ha,hi⟩
  simpa using p.circles.mem_iff.mp h

def order (c : L) (a : Piece) := c.filter a.cuffs.contains

private theorem bit3 (x y z : ℤ) (h : (x+y+z)%2 = 0) :
    xor (Pf.Homology.parity x) (xor (Pf.Homology.parity y) (Pf.Homology.parity z)) = false := by
  unfold Pf.Homology.parity
  by_cases a : x%2=1 <;> by_cases b : y%2=1 <;> by_cases d : z%2=1 <;>
    simp [a,b,d] <;> omega

variable (len : c.length = 6) (force : ForcedPants g c q)
  (crossed : ∀ t ∈ g, ∀ i ∈ c, cross t i =
    Pf.Homology.parity (intersection (v (rank t)) (v (rank i))))
include len force crossed in
theorem localRow {a : Piece} (ha : a ∈ p.rows) :
    a.cuffs.Nodup ∧ Possible g c (order c a) := by
  have three := ((p.pants len).2 a ha).2
  obtain ⟨i,j,k,e⟩ : ∃ i j k, a.cuffs = [i,j,k] := by
    revert three
    generalize a.cuffs = u
    intro l
    cases u with
    | nil => simp at l
    | cons i u =>
      cases u with
      | nil => simp at l
      | cons j u =>
        cases u with
        | nil => simp at l
        | cons k u =>
          obtain rfl : u = [] := by simpa using l
          exact ⟨i,j,k,rfl⟩
  have s := p.support ha
  rw [e] at s
  have hi := s (show i ∈ [i,j,k] by simp)
  have hj := s (show j ∈ [i,j,k] by simp)
  have hk := s (show k ∈ [i,j,k] by simp)
  have even : evenAt g i j k = true := by
    apply List.all_eq_true.mpr
    intro t ht
    have z := p.pairing a ha (rank t)
    simp only [e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc] at z
    simp only [crossed t ht i hi,crossed t ht j hj,crossed t ht k hk,bit3 _ _ _ z]
    rfl
  rw [e]
  exact ⟨force.noLoop i hi j hj k hk even, i,hi,j,hj,k,hk,even,by simp [order,e,canonical]⟩

private theorem occurrences (r : List Piece) (i : ℕ) (hi : i ∈ c)
    (nd : ∀ a ∈ r, a.cuffs.Nodup) :
    ((r.map (order c)).filter fun s => s.contains i).length =
      (r.map Piece.cuffs).flatten.count i := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have k := ih (fun x hx => nd x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.flatten_cons,List.count_append,List.filter_cons]
    by_cases h : i ∈ a.cuffs
    · have b : (order c a).contains i = true := by simp [order,h,hi]
      rw [if_pos b,List.length_cons,k,List.count_eq_one_of_mem (nd a (by simp)) h]
      omega
    · have b : (order c a).contains i = false := by simp [order,h]
      rw [if_neg (by simp only [b,Bool.false_eq_true,not_false_eq_true]),k,List.count_eq_zero_of_not_mem h,zero_add]

include len force crossed in
theorem tetrahedral (nd : c.Nodup) :
    (p.rows.map (order c)).Perm (stars g c q) := by
  have a {t : Piece} (ht : t ∈ p.rows) := p.localRow len force crossed ht
  have b : twice c (p.rows.map (order c)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [occurrences p.rows i hi (fun x hx => (a hx).1),
      p.circles.count_eq i,List.count_append,List.count_eq_one_of_mem nd hi]
    rfl
  have all : ∀ u ∈ p.rows.map (order c), Possible g c u := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact (a hx).2
  have four : (p.rows.map (order c)).length = 4 := by rw [List.length_map,(p.pants len).1]
  revert all b four
  generalize p.rows.map (order c) = r
  intro b all four
  match r with
  | [w,x,y,z] =>
    exact force.unique w x y z (all _ (by simp)) (all _ (by simp))
      (all _ (by simp)) (all _ (by simp)) b
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at four

#print axioms tetrahedral
end Pieces
end
end Klein.Primitive
