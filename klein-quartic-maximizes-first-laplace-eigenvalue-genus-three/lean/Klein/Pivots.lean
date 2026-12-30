import Enumerate
import Expansion
namespace Klein.Search
open Pf
def clean (s : Sign) (xs : L) := ∀ x ∈ xs, s.bit x = false
def consistent (s : Sign) (p : Option L) := ∃ q, p = some q ∧ clean s q

theorem push {s : Sign} {x : Nat} {p : L} (hx : s.bit x = false) (hp : clean s p) :
    consistent s (insertRow x p) := by
  induction p generalizing x with
  | nil =>
    rw [insertRow]
    split
    · exact ⟨[],rfl,hp⟩
    split
    · subst x; simp [s.unit] at hx
    exact ⟨_,rfl,by simp [clean,hx]⟩
  | cons y ys ih =>
    simp only [clean,List.forall_mem_cons] at hp
    rw [insertRow]
    split
    · exact ⟨_,rfl,by simpa [clean] using hp⟩
    split
    · subst x; simp [s.unit] at hx
    dsimp
    split
    · obtain ⟨q,e,hq⟩ := ih (x := x ^^^ y) (by simp [s.add,hx,hp.1]) hp.2
      exact ⟨y::q,by rw [e]; rfl,by simpa [clean,hp.1] using hq⟩
    split
    · exact ⟨_,rfl,by simp only [clean,List.forall_mem_cons]; exact ⟨hx,hp⟩⟩
    obtain ⟨q,e,hq⟩ := ih hx hp.2
    exact ⟨y::q,by rw [e]; rfl,by simpa [clean,hp.1] using hq⟩

theorem accumulate {s : Sign} {p rs : L} (hp : clean s p) (hr : clean s rs) :
    consistent s (extend p rs) := by
  induction rs generalizing p with
  | nil => exact ⟨p,rfl,hp⟩
  | cons x xs ih =>
    simp only [clean,List.forall_mem_cons] at hr
    obtain ⟨q,e,hq⟩ := push hr.1 hp
    rw [extend,e]; exact ih hq hr.2

def Diamonds (s : Sign) (g : L) := ∀ i ∈ g, ∀ j ∈ g, ∀ c ∈ g, ∀ d ∈ g,
    cross i j = true → cross c i = true → cross c j = true →
    cross d i = true → cross d j = true → cross c d = false →
    s.bit (rowD i j c d) = false

theorem newRows {s : Sign} {g big : L} {v : Nat} (h : Diamonds s big)
    (a : v ∈ big) (b : g ⊆ big) : clean s (fresh v g) := by
  intro r hr
  simp only [fresh,List.mem_append,List.mem_flatMap,List.mem_filter,List.mem_map,
    Bool.and_eq_true,Bool.not_eq_true'] at hr
  rcases hr with ⟨j,⟨hj,vj⟩,c,⟨⟨hc,_⟩,cv,cj⟩,d,⟨⟨⟨hd,_⟩,dv,dj⟩,_,cd⟩,rfl⟩ |
    ⟨i,⟨hi,vi⟩,j,⟨⟨hj,vj⟩,_,ij⟩,d,⟨⟨hd,vd⟩,di,dj⟩,rfl⟩
  · exact h v a j (b hj) c (b hc) d (b hd) vj cv cj dv dj cd
  · exact h i (b hi) j (b hj) v a d (b hd) ij vi vj di dj vd

theorem initOK {s : Sign} {g big : L} (h : Diamonds s big) (b : g ⊆ big) :
    consistent s (initial g) := by
  induction g with
  | nil => exact ⟨[],rfl,by simp [clean]⟩
  | cons v g ih =>
    have t : g ⊆ big := fun _ hi => b (List.mem_cons_of_mem _ hi)
    obtain ⟨p,e,hp⟩ := ih t
    rw [initial,e]
    exact accumulate hp (newRows h (b (by simp)) t)
end Klein.Search
