import Buckets
import LocalSeeds
namespace Klein.Seed

def legalPairs (s : List Nat) := s.Pairwise (fun a b => legal a b = true)
def starts (s : List Nat) (m : Nat) : Prop :=
  triple (s.map (act m)) = true ∨ (capped s ∧ pair (s.map (act m)) = true)

theorem inPool {s : List Nat} {x p : Nat} (h : x ∈ bucket s p) : x ∈ pool p := by
  have e : x/8 = p := by simpa using (List.mem_filter.mp h).2
  exact List.mem_map.mpr ⟨x%8,List.mem_range.mpr (by omega),by omega⟩

theorem reduce (s : List Nat) (h : bounded s) (n : s.length = 13) (l : legalPairs s) :
    ∃ m ∈ maps, starts s m := by
  have sub (p) : bucket s p ⊆ s := fun _ hx => (List.mem_filter.mp hx).1
  have ok (p) : legalPairs (bucket s p) := List.Pairwise.filter _ l
  rcases splitCases s h n with ⟨p,hp,t⟩ | ⟨cap,p,hp,t⟩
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
    have d := List.all_eq_true.mp c z (inPool (by rw [e]; simp : z ∈ bucket s p))
    have hit3 : hit triple [x,y,z] = true := by simpa [a.1.1,a.1.2.1,a.2.1.1] using d
    obtain ⟨m,hm,q⟩ := List.any_eq_true.mp hit3
    have u : [x,y,z] ⊆ bucket s p := by rw [e]; simp [List.subset_def]
    have v := List.map_subset (act m) (List.Subset.trans u (sub p))
    simp only [triple,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at q
    refine ⟨m,hm,Or.inl ?_⟩
    simp only [triple,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem]
    exact q.imp (fun w => ⟨⟨v w.1.1,v w.1.2⟩,v w.2⟩) (fun w => ⟨⟨v w.1.1,v w.1.2⟩,v w.2⟩)
  · obtain ⟨x,y,r,e⟩ : ∃ x y r, bucket s p = x::y::r := by
      unfold size at t
      match e : bucket s p with
      | [] | [_] => simp [e] at t
      | x::y::r => exact ⟨x,y,r,rfl⟩
    have a := ok p
    simp only [legalPairs,e,List.pairwise_cons,List.forall_mem_cons] at a
    have test := List.all_eq_true.mp two p hp
    have b := List.all_eq_true.mp test x (inPool (by rw [e]; simp : x ∈ bucket s p))
    have c := List.all_eq_true.mp b y (inPool (by rw [e]; simp : y ∈ bucket s p))
    have hit2 : hit pair [x,y] = true := by simpa [a.1.1] using c
    obtain ⟨m,hm,q⟩ := List.any_eq_true.mp hit2
    have u : [x,y] ⊆ bucket s p := by rw [e]; simp [List.subset_def]
    have v := List.map_subset (act m) (List.Subset.trans u (sub p))
    refine ⟨m,hm,Or.inr ⟨cap,?_⟩⟩
    simp only [pair,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at q ⊢
    exact ⟨v q.1,q.2.imp (fun w => v w) (fun w => v w)⟩
#print axioms reduce
end Klein.Seed
