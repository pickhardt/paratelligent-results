import Pivots
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup
namespace Klein.Search
open Pf
set_option maxHeartbeats 1500000

structure Family (cap : Bool) (s : Sign) (g : L) : Prop where
  length : g.length = 19
  unique : g.Nodup
  small : ∀ x ∈ g, x < 64
  triangles : ∀ x ∈ g, ∀ y ∈ g, cross x y = true → (x ^^^ y) ∉ g
  limit : cap = true → ∀ p, 0 < p → (g.filter fun y => y/8 == p).length ≤ 2
  diamonds : Diamonds s g

variable {cap : Bool} {s : Sign} {g u t p : L}
theorem keep (h : Family cap s g) {x : Nat} (hx : x ∈ g) (lo : 8 ≤ x)
    (sub : u ⊆ g) (n : u.Nodup) (ne : x ∉ u) : valid cap u x = true := by
  unfold valid
  rw [Bool.and_eq_true,List.all_eq_true]
  constructor
  · cases e : cap with
    | false => simp
    | true =>
      have l := h.limit e (x/8) (by omega)
      have a : x::u ⊆ g := by simp [List.cons_subset,hx,sub]
      have b := ((List.nodup_cons.mpr ⟨ne,n⟩).subperm a).filter (fun y => y/8 == x/8)
      have r := b.length_le.trans l
      simp [List.filter_cons] at r; simp; omega
  · intro y hy
    by_cases e : cross x y = true
    · have no : (x ^^^ y) ∉ u := fun a => h.triangles x hx y (sub hy) e (sub a)
      simp [e,no]
    · simp [e]

def span (g u t : L) := ∀ x ∈ g, x ∉ u → x ∈ t ∧ 8 ≤ x

theorem prune (h : Family cap s g) (sub : u ⊆ g) (n : u.Nodup) (a : span g u t) :
    span g u (t.filter (valid cap u)) := by
  intro x hx ne
  obtain ⟨i,l⟩ := a x hx ne
  exact ⟨List.mem_filter.mpr ⟨i,keep h hx l sub n ne⟩,l⟩

theorem completeTree (h : Family cap s g) (k : Nat) (fuel : t.length < k)
    (sub : u ⊆ g) (n : u.Nodup) (a : span g u t) (hp : clean s p) :
    ∃ w ∈ tree cap k u t p, List.Perm w g := by
  induction k generalizing t u p with
  | zero => omega
  | succ k ih =>
    have big : g ⊆ u ++ t := by
      intro x hx
      by_cases e : x ∈ u
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (a x hx e).1
    have size := (h.unique.subperm big).length_le
    rw [List.length_append,h.length] at size
    rw [tree.eq_def]; dsimp only
    split
    next e => exact ⟨u,by simp,(n.subperm sub).perm_of_length_le (by rw [e,h.length])⟩
    next e =>
      rw [if_neg (by omega)]
      cases t with
      | nil =>
        have b := (n.subperm sub).length_le
        rw [h.length] at b
        simp at size; omega
      | cons x xs =>
        have f : xs.length < k := by simp at fuel; omega
        by_cases take : x ∈ g ∧ x ∉ u
        · have su : x::u ⊆ g := by simp [List.cons_subset,take.1,sub]
          have nu := List.nodup_cons.mpr ⟨take.2,n⟩
          have b : span g (x::u) xs := by
            intro y hy ne
            simp only [List.mem_cons,not_or] at ne
            obtain ⟨v,l⟩ := a y hy ne.2
            exact ⟨(List.mem_cons.mp v).resolve_left ne.1,l⟩
          obtain ⟨q,eq,hq⟩ := accumulate hp (newRows h.diamonds take.1 sub)
          obtain ⟨w,hw,pr⟩ := ih (lt_of_le_of_lt (List.length_filter_le _ _) f) su nu (prune h su nu b) hq
          exact ⟨w,by simp [eq,hw],pr⟩
        · have b : span g u xs := by
            intro y hy ne
            obtain ⟨v,l⟩ := a y hy ne
            exact ⟨(List.mem_cons.mp v).resolve_left (by rintro rfl; exact take ⟨hy,ne⟩),l⟩
          obtain ⟨w,hw,pr⟩ := ih f sub n b hp
          refine ⟨w,?_,pr⟩
          cases eq : extend p (fresh x u) <;> simp [eq,hw]

theorem completeRun (h : Family cap s g) (sub : u ⊆ g) (n : u.Nodup)
    (low : ∀ x ∈ g, x ∉ u → 8 ≤ x) : ∃ w ∈ run cap u, List.Perm w g := by
  obtain ⟨p,e,hp⟩ := initOK h.diamonds sub
  unfold run
  rw [e]
  apply completeTree h _ _ sub n _ hp
  · exact lt_of_le_of_lt (List.length_filter_le _ _) (by simp)
  · intro x hx ne
    have l := low x hx ne
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (h.small _ hx),
      by simp [l,ne,keep h hx l sub n ne]⟩,l⟩
#print axioms completeRun
end Klein.Search
