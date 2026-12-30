import Buckets
namespace Klein.Seed

theorem fiber {m : Nat} (h : table m = true) {s : List Nat} (b : bounded s)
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

theorem capImage {m : Nat} (h : table m = true) {s : List Nat} (b : bounded s)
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
end Klein.Seed
