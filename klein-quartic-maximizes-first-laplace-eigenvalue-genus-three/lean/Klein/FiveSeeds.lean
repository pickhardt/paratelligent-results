import FiveSeedsLocal
/-!
# From five distinguished labels to the finite search

If all seven nonzero projections have size at most two, fourteen labels
force two in every projection. Only projection 2 needs a pair check. In
the other case take any three in a large group. No geometric restriction
on these labels is used except distinctness and the exclusion of a
dependent crossing triangle with one distinguished vertex.
-/
namespace Klein.Five
open Seed Pf

theorem splitCases (s : List Nat) (h : bounded s) (n : s.length = 14) :
    (∃ p ∈ [1,2,3,4,5,6,7], 3 ≤ size s p) ∨ (capped s ∧ 2 ≤ size s 2) := by
  by_cases c : capped s
  · right
    refine ⟨c, ?_⟩
    have e := partition s h
    have a := c 1
    have b := c 3
    have d := c 4
    have f := c 5
    have j := c 6
    have k := c 7
    omega
  left
  obtain ⟨p,hp⟩ := Classical.not_forall.mp c
  have ne : bucket s p ≠ [] := by intro e; simp [size,e] at hp
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨xs,eq⟩ := List.mem_filter.mp hx
  have ha := h x xs
  have he : x/8 = p := by simpa using eq
  exact ⟨p,by simp; omega,by omega⟩

theorem fiber {m : Nat} (h : table5 m = true) {s : List Nat} (b : bounded s)
    {x : Nat} (a : x < 64) :
    bucket (s.map (act m)) (act m x / 8) = (bucket s (x/8)).map (act m) := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    have u := List.all_eq_true.mp h y (List.mem_range.mpr (b y (by simp)).2)
    simp only [Bool.and_eq_true] at u
    have v := List.all_eq_true.mp u.2 x (List.mem_range.mpr a)
    simp only [Bool.and_eq_true,beq_iff_eq] at v
    specialize ih (fun i hi => b i (by simp [hi]))
    unfold bucket at *
    simp only [List.map_cons,List.filter_cons,v.2,ih]
    split <;> rfl

theorem capImage {m : Nat} (h : table5 m = true) {s : List Nat} (b : bounded s)
    (c : capped s) : capped (s.map (act m)) := by
  intro p
  by_cases e : bucket (s.map (act m)) p = []
  · simp [size,e]
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨mem,eq⟩ := List.mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have z : act m x / 8 = p := by simpa using eq
  unfold size
  rw [← z,fiber h b (b _ hx).2,List.length_map]
  exact c _

def legalPairs (s : List Nat) := s.Pairwise (fun a b => legal a b = true)

theorem allowed {s : List Nat} (d : s.Nodup)
    (tri : ∀ i ∈ base5 ++ s, ∀ j ∈ base5 ++ s, cross i j = true →
      (i ^^^ j) ∉ base5 ++ s) : legalPairs s := by
  have aux (t : List Nat) (sub : t ⊆ s) (n : t.Nodup) : legalPairs t := by
    induction t with
    | nil => exact List.Pairwise.nil
    | cons x t ih =>
      obtain ⟨ne,d⟩ := List.nodup_cons.mp n
      refine List.pairwise_cons.mpr ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) d⟩
      intro y hy
      have xy : x ≠ y := by intro e; exact ne (e.symm ▸ hy)
      have a : x ∈ base5 ++ s := List.mem_append_right _ (sub (by simp))
      have b : y ∈ base5 ++ s := List.mem_append_right _ (sub (by simp [hy]))
      by_cases c : cross x y = true
      · have e := tri x a y b c
        have z : ¬ (1 ≤ (x ^^^ y) ∧ (x ^^^ y) ≤ 5) := by
          intro hz
          apply e
          apply List.mem_append_left
          simp [base5]; omega
        simp [legal,xy,c]; omega
      · simp [legal,xy,c]
  exact aux s (fun _ h => h) d

theorem inPool {s : List Nat} {x p : Nat} (h : x ∈ bucket s p) : x ∈ pool p := by
  have e : x/8 = p := by simpa using (List.mem_filter.mp h).2
  exact List.mem_map.mpr ⟨x%8,List.mem_range.mpr (by omega),by omega⟩

theorem liftHit {w : List (List Nat)} {t s : List Nat} (q : hit w t = true) (a : t ⊆ s) :
    ∃ m ∈ changes, ∃ z ∈ w, z ⊆ s.map (act m) := by
  obtain ⟨m,hm,r⟩ := List.any_eq_true.mp q
  obtain ⟨z,hz,g⟩ := List.any_eq_true.mp r
  refine ⟨m,hm,z,hz,?_⟩
  intro i hi
  exact List.map_subset (act m) a (List.contains_iff_mem.mp (List.all_eq_true.mp g i hi))

theorem normalize {s : List Nat} (h : bounded s) (n : s.length = 14) (d : s.Nodup)
    (tri : ∀ i ∈ base5 ++ s, ∀ j ∈ base5 ++ s, cross i j = true →
      (i ^^^ j) ∉ base5 ++ s) :
    ∃ m, table5 m = true ∧ (base5.map (act m)).Perm base5 ∧
      ((∃ w ∈ triples, w ⊆ s.map (act m)) ∨
        (capped (s.map (act m)) ∧ ∃ w ∈ pairs, w ⊆ s.map (act m))) := by
  have sub (p) : bucket s p ⊆ s := fun _ hx => (List.mem_filter.mp hx).1
  have ok (p) : legalPairs (bucket s p) := List.Pairwise.filter _ (allowed d tri)
  rcases splitCases s h n with ⟨p,hp,t⟩ | ⟨cap,t⟩
  · obtain ⟨x,y,z,r,e⟩ : ∃ x y z r, bucket s p = x::y::z::r := by
      unfold size at t
      match e : bucket s p with
      | [] | [_] | [_,_] => simp [e] at t
      | x::y::z::r => exact ⟨x,y,z,r,rfl⟩
    have a := ok p
    simp only [legalPairs,e,List.pairwise_cons,List.forall_mem_cons] at a
    have test := List.all_eq_true.mp three p hp
    have b := List.all_eq_true.mp test x (inPool (by rw [e]; simp : x ∈ bucket s p))
    have c := List.all_eq_true.mp b y (inPool (by rw [e]; simp : y ∈ bucket s p))
    have f := List.all_eq_true.mp c z (inPool (by rw [e]; simp : z ∈ bucket s p))
    have hit3 : hit triples [x,y,z] = true := by simpa [a.1.1,a.1.2.1,a.2.1.1] using f
    have u : [x,y,z] ⊆ bucket s p := by rw [e]; simp [List.subset_def]
    obtain ⟨m,hm,q⟩ := liftHit hit3 (List.Subset.trans u (sub p))
    exact ⟨m,List.all_eq_true.mp checked m hm,
      List.isPerm_iff.mp (List.all_eq_true.mp changeBase m hm),Or.inl q⟩
  · obtain ⟨x,y,r,e⟩ : ∃ x y r, bucket s 2 = x::y::r := by
      unfold size at t
      match e : bucket s 2 with
      | [] | [_] => simp [e] at t
      | x::y::r => exact ⟨x,y,r,rfl⟩
    have a := ok 2
    simp only [legalPairs,e,List.pairwise_cons,List.forall_mem_cons] at a
    have b := List.all_eq_true.mp two x (inPool (by rw [e]; simp : x ∈ bucket s 2))
    have c := List.all_eq_true.mp b y (inPool (by rw [e]; simp : y ∈ bucket s 2))
    have hit2 : hit pairs [x,y] = true := by simpa [a.1.1] using c
    have u : [x,y] ⊆ bucket s 2 := by rw [e]; simp [List.subset_def]
    obtain ⟨m,hm,q⟩ := liftHit hit2 (List.Subset.trans u (sub 2))
    have tm := List.all_eq_true.mp checked m hm
    exact ⟨m,tm,List.isPerm_iff.mp (List.all_eq_true.mp changeBase m hm),
      Or.inr ⟨capImage tm h cap,q⟩⟩
#print axioms normalize
end Klein.Five
