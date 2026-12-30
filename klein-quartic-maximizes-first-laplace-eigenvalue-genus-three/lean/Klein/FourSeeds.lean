import FourSeedsLocal
namespace Klein.Four
open Seed Pf

/-- Once every remaining label has nonzero projection, one of the seven
projections must occur at least three times. -/
theorem pigeonhole {s : List Nat} (h : bounded s) (n : 14 < s.length) :
    ∃ p ∈ [1,2,3,4,5,6,7], 3 ≤ size s p := by
  by_cases c : capped s
  · have e := partition s h
    have a := c 1
    have b := c 2
    have d := c 3
    have f := c 4
    have j := c 5
    have k := c 6
    have t := c 7
    omega
  obtain ⟨p,hp⟩ := Classical.not_forall.mp c
  have ne : bucket s p ≠ [] := by intro e; simp [size,e] at hp
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨xs,eq⟩ := List.mem_filter.mp hx
  have ha := h x xs
  have he : x/8 = p := by simpa using eq
  exact ⟨p,by simp; omega,by omega⟩

def legalPairs (z : Bool) (s : List Nat) := s.Pairwise (fun a b => legal z a b = true)

theorem allowed {z : Bool} {s : List Nat} (d : s.Nodup)
    (tri : ∀ i ∈ base4 z ++ s, ∀ j ∈ base4 z ++ s, cross i j = true →
      (i ^^^ j) ∉ base4 z ++ s) : legalPairs z s := by
  exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne => by
    change i ≠ j at ne
    by_cases c : cross i j = true
    · have u := tri i (List.mem_append_right _ hi) j (List.mem_append_right _ hj) c
      have v : (i ^^^ j) ∉ base4 z := fun e => u (List.mem_append_left _ e)
      simp [legal,c,v,ne]
    · simp [legal,c,ne]) d

theorem inPool {s : List Nat} {x p : Nat} (h : x ∈ bucket s p) : x ∈ pool p := by
  have e : x/8 = p := by simpa using (List.mem_filter.mp h).2
  exact List.mem_map.mpr ⟨x%8,List.mem_range.mpr (by omega),by omega⟩

theorem normalize {z : Bool} {s : List Nat} (h : bounded s) (n : s.length = 15) (d : s.Nodup)
    (tri : ∀ i ∈ base4 z ++ s, ∀ j ∈ base4 z ++ s, cross i j = true →
      (i ^^^ j) ∉ base4 z ++ s) :
    ∃ m, table4 m = true ∧ ((base4 z).map (act m)).Perm (base4 z) ∧
      ∃ w ∈ triples z, w ⊆ s.map (act m) := by
  obtain ⟨p,hp,t⟩ := pigeonhole h (by omega)
  have sub : bucket s p ⊆ s := fun _ hx => (List.mem_filter.mp hx).1
  have a : legalPairs z (bucket s p) := List.Pairwise.filter _ (allowed d tri)
  obtain ⟨x,y,v,r,e⟩ : ∃ x y v r, bucket s p = x::y::v::r := by
    unfold size at t
    match e : bucket s p with
    | [] | [_] | [_,_] => simp [e] at t
    | x::y::v::r => exact ⟨x,y,v,r,rfl⟩
  simp only [legalPairs,e,List.pairwise_cons,List.forall_mem_cons] at a
  have test := List.all_eq_true.mp (three z) p hp
  have b := List.all_eq_true.mp test x (inPool (by rw [e]; simp : x ∈ bucket s p))
  have c := List.all_eq_true.mp b y (inPool (by rw [e]; simp : y ∈ bucket s p))
  have f := List.all_eq_true.mp c v (inPool (by rw [e]; simp : v ∈ bucket s p))
  have hit3 : hit z [x,y,v] = true := by simpa [a.1.1,a.1.2.1,a.2.1.1] using f
  have u : [x,y,v] ⊆ bucket s p := by rw [e]; simp [List.subset_def]
  obtain ⟨m,hm,q⟩ := List.any_eq_true.mp hit3
  obtain ⟨w,hw,g⟩ := List.any_eq_true.mp q
  refine ⟨m,List.all_eq_true.mp (checked z) m hm,
    List.isPerm_iff.mp (List.all_eq_true.mp (changeBase z) m hm),w,hw,?_⟩
  intro i hi
  exact List.map_subset (act m) (List.Subset.trans u sub)
    (List.contains_iff_mem.mp (List.all_eq_true.mp g i hi))

#print axioms normalize
end Klein.Four
