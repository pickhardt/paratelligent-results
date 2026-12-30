import Normalize
namespace Klein.Seed
def bucket (s : List Nat) (p : Nat) := s.filter fun x => x/8 == p
def size (s : List Nat) (p : Nat) := (bucket s p).length
def bounded (s : List Nat) := ∀ x ∈ s, 8 ≤ x ∧ x < 64
def capped (s : List Nat) := ∀ p, size s p ≤ 2

theorem partition (s : List Nat) (h : bounded s) :
    size s 1 + size s 2 + size s 3 + size s 4 +
    size s 5 + size s 6 + size s 7 = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha := h a (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    have t : a/8 = 1 ∨ a/8 = 2 ∨ a/8 = 3 ∨ a/8 = 4 ∨ a/8 = 5 ∨ a/8 = 6 ∨ a/8 = 7 := by omega
    unfold size bucket at *
    rcases t with e|e|e|e|e|e|e <;> simp [List.filter_cons,e] <;> omega

theorem splitCases (s : List Nat) (h : bounded s) (n : s.length = 13) :
    (∃ p ∈ [1,2,3,4,5,6,7], 3 ≤ size s p) ∨
    (capped s ∧ ∃ p ∈ [3,5,6], 2 ≤ size s p) := by
  by_cases c : capped s
  · right
    refine ⟨c, ?_⟩
    have e := partition s h
    have a := c 1
    have b := c 2
    have d := c 4
    have f := c 7
    have z : 2 ≤ size s 3 ∨ 2 ≤ size s 5 ∨ 2 ≤ size s 6 := by omega
    rcases z with u|u|u
    · exact ⟨3,by simp,u⟩
    · exact ⟨5,by simp,u⟩
    · exact ⟨6,by simp,u⟩
  left
  obtain ⟨p,hp⟩ := Classical.not_forall.mp c
  have ne : bucket s p ≠ [] := by intro e; simp [size,e] at hp
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨xs,eq⟩ := List.mem_filter.mp hx
  have ha := h x xs
  have he : x/8 = p := by simpa using eq
  exact ⟨p,by simp; omega,by omega⟩
end Klein.Seed
