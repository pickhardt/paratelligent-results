import GDTrace
import BoxLocation
import Mathlib.Data.Finset.Card

/-! # From the endpoint length labels to the marked box

The endpoint data specify the lengths of the six cuffs and the fifteen
perpendicular-frame products. Ten of the twelve triangles, and all
three quadrilaterals, belong to the first nineteen. Taking the complement
of ten short triangles selects the omitted pair. -/
namespace Klein.Box
open Tetra Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def Early (x : Point) (l : ℕ → ℝ) (i : Fin 15) : Prop :=
  ∃ j < 19, halfTrace i x = cosh (l j / 2)

structure Endpoint (x : Point) (l : ℕ → ℝ) : Prop where
  cuffs : ∀ k : Fin 12, k.val < 6 → ∃ j < 19, x k = l j/2
  traces : ∀ i : Fin 15, ∃ j, halfTrace i x = cosh (l j/2)
  quads : ∀ i : Fin 15, 12 ≤ i.val → Early x l i
  triangles : ∃ s : Finset (Fin 12), 10 ≤ s.card ∧
    ∀ i ∈ s, Early x l (i.castLE (by decide : 12 ≤ 15))

namespace Endpoint
variable {x : Point} {l : ℕ → ℝ} (b : Endpoint x l)
include b

theorem omitted :
    ∃ p q : Fin 12, p.val < q.val ∧
      ∀ i : Fin 15, i.val ≠ p.val → i.val ≠ q.val → Early x l i := by
  obtain ⟨s,card,short⟩ := b.triangles
  obtain ⟨t,sub,ten⟩ := Finset.exists_subset_card_eq card
  have two : (univ \ t).card = 2 := by
    rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin,ten]
  obtain ⟨u,v,ne,complement⟩ := card_eq_two.mp two
  have rest (i : Fin 15) (hu : i.val ≠ u.val) (hv : i.val ≠ v.val) : Early x l i := by
    by_cases hi : i.val < 12
    · let a : Fin 12 := ⟨i.val,hi⟩
      have h : a ∈ t := by
        apply Classical.byContradiction
        intro h
        have m : a ∈ univ \ t := mem_sdiff.mpr ⟨mem_univ _,h⟩
        rw [complement,mem_insert,mem_singleton] at m
        exact m.elim (fun k => hu (congrArg Fin.val k)) (fun k => hv (congrArg Fin.val k))
      exact short a (sub h)
    exact b.quads i (le_of_not_gt hi)
  rcases lt_or_gt_of_ne ne with k|k
  · exact ⟨u,v,k,rest⟩
  · exact ⟨v,u,k,fun i hv hu => rest i hu hv⟩

theorem location (pos : Positive x) : Nonempty (Location x l) := by
  obtain ⟨p,q,o,e⟩ := b.omitted
  have d : p ≠ q := fun h => o.ne (congrArg Fin.val h)
  have chooseIndex (i : Fin 15) :
      ∃ j, ((chart p q d).retained i → j < 19) ∧ (word i).value x = cosh (l j/2) := by
    rw [trace_expansion i pos]
    by_cases keep : (chart p q d).retained i
    · obtain ⟨j,hj,r⟩ := e i keep.1 keep.2
      exact ⟨j,fun _ => hj,r⟩
    obtain ⟨j,r⟩ := b.traces i
    exact ⟨j,fun k => (keep k).elim,r⟩
  choose index h r using chooseIndex
  exact ⟨⟨p,q,o,d,b.cuffs,index,h,r⟩⟩

#print axioms location
end Endpoint
end
end Klein.Box
