import Seventh
import Cap
import Reduce
import Relabel
namespace Klein.Seed
open Klein.Pf

structure Restrictions (s : List Nat) : Prop where
  count : s.length = 13
  nz : 0 ∉ s
  separate : ∀ x ∈ base, x ∉ s
  distinct : s.Nodup
  triangles : ∀ i ∈ base ++ s, ∀ j ∈ base ++ s, cross i j = true →
    (i ^^^ j) ∉ base ++ s
  diamonds : ∃ A, Signed (base ++ s) A ∧
    ∀ i ∈ base ++ s, ∀ j ∈ base ++ s, ∀ c ∈ base ++ s, ∀ d ∈ base ++ s,
    cross i j = true → cross c i = true → cross c j = true →
    cross d i = true → cross d j = true → cross c d = false →
    A c i * A c j = A d i * A d j

theorem allowed {s : List Nat} (r : Restrictions s) : legalPairs s := by
  have aux (t : List Nat) (sub : t ⊆ s) (n : t.Nodup) : legalPairs t := by
    induction t with
    | nil => exact List.Pairwise.nil
    | cons x t ih =>
      obtain ⟨ne,d⟩ := List.nodup_cons.mp n
      refine List.pairwise_cons.mpr ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) d⟩
      intro y hy
      have xy : x ≠ y := by intro e; exact ne (e.symm ▸ hy)
      have a : x ∈ base ++ s := List.mem_append_right _ (sub (by simp))
      have b : y ∈ base ++ s := List.mem_append_right _ (sub (by simp [hy]))
      by_cases c : cross x y = true
      · have e := r.triangles x a y b c
        have z : ¬ (1 ≤ (x ^^^ y) ∧ (x ^^^ y) ≤ 6) := by
          intro hz
          apply e
          apply List.mem_append_left
          simp [base]; omega
        simp [legal,xy,c]; omega
      · simp [legal,xy,c]
  exact aux s (fun _ h => h) r.distinct

/-- Finite obligation left to a proof-producing enumeration. Both the seed
and the optional cap are tested on the new labels. -/
def Exhaustion : Prop :=
  ∀ s : List Nat, Restrictions s → bounded s → ∀ m ∈ maps,
    (triple (s.map (act m)) = true ∨
      (capped (s.map (act m)) ∧ pair (s.map (act m)) = true)) →
    Covered ((base ++ s).map (act m))

theorem fromBranches (search : Exhaustion) {s : List Nat} {M : Matrix}
    (r : Restrictions s) (ind : NoSeven (base ++ s))
    (a : Signed (base ++ s) M) (v : AllEight (base ++ s) M) :
    Classified (base ++ s) := by
  have nd : (base ++ s).Nodup := by
    have d := r.separate
    have l := r.distinct
    simp [base,List.nodup_cons] at d ⊢
    exact ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2,l⟩
  have b := upperLabels a nd r.nz ind
  obtain ⟨m,hm,start⟩ := reduce s b r.count (allowed r)
  have good := List.all_eq_true.mp checked m hm
  apply classifyRelabeled good _ ind a v
  apply search s r b m hm
  exact start.imp_right (fun t => ⟨capImage good b t.1,t.2⟩)

#print axioms fromBranches
end Klein.Seed
