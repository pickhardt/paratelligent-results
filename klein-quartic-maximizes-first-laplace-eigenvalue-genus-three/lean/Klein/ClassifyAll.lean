import Grow
import Exhaustion
namespace Klein.Six
open Pf Seed Search
set_option maxHeartbeats 2500000

/-- Pick a six-element set, then put it first in a symplectic basis chosen
for this set. The permutation is retained to recover the original order. -/
theorem mark {g : L} (h : System g) :
    ∃ (f : Nat → Nat) (v : L), Witt.Isometry f ∧
      (base ++ v).Perm (g.map f) ∧ System (base ++ v) := by
  obtain ⟨xs,b,d,n,a⟩ := six h
  obtain ⟨f,hf,p⟩ := Witt.normalize d n (fun _ i => h.bounds _ (b i)) a
  have sub : base ⊆ g.map f := List.Subset.trans p.symm.subset (List.map_subset _ b)
  obtain ⟨v,r,s⟩ := splitOff (h.map hf) (by decide : base.Nodup) sub
  exact ⟨f,v,hf,r,s⟩

theorem extra {g v : L} {f : Nat → Nat} (h : System g)
    (hf : Witt.Isometry f) (r : (base ++ v).Perm (g.map f))
    (s : System (base ++ v)) (no : NoSeven g) : bounded v := by
  apply extraBound (show base.length = 6 by rfl) (by decide) s
  intro bad
  obtain ⟨t,b,d,l,a⟩ := pullSet h hf r.subset bad
  apply no t (fun _ i => b i)
  simp only [independent7,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true']
  exact ⟨⟨l,d⟩,a⟩

theorem restrict {v : L} (s : System (base ++ v)) : Restrictions v := by
  have e := s.count
  rw [List.length_append,show base.length = 6 from rfl] at e
  obtain ⟨_,d,b⟩ := List.nodup_append.mp s.unique
  refine ⟨by omega,?_,fun _ i => b i,d,s.triangles,s.diamonds⟩
  exact fun z => (Nat.lt_irrefl 0) (s.bounds _ (List.mem_append_right base z)).1

/-- No ordering or independent seed is part of this statement. In
particular the two matrix conditions and NoSeven are on the input labels. -/
theorem classifyAll {g : L} {A : Matrix} (h : System g) (no : NoSeven g)
    (a : Signed g A) (rank : AllEight g A) : Classified g := by
  obtain ⟨f,v,hf,r,s⟩ := mark h
  have b := extra h hf r s no
  have u := restrict s
  obtain ⟨m,mem,start⟩ := reduce v b u.count (allowed u)
  have good := List.all_eq_true.mp checked m mem
  obtain ⟨xs,p,l⟩ := exhaustive v u b m mem
    (start.imp_right (fun t => ⟨capImage good b t.1,t.2⟩))
  apply classifyIsometry ((isoTable good).comp hf) _ no a rank
  refine ⟨xs,?_,l⟩
  simpa only [List.map_map] using p.trans (r.map (act m))
#print axioms classifyAll
end Klein.Six
