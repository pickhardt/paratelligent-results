import SixSearch
import Completeness
import Buckets
namespace Klein.Six
open Pf Search Seed
set_option maxHeartbeats 2000000

def Has (n : Nat) (g : L) := ∃ t : L, t ⊆ g ∧ t.Nodup ∧ t.length = n ∧
    ∀ x ∈ t, ∀ y ∈ t, cross x y = false

theorem sym (x y : Nat) : cross x y = cross y x := by
  unfold cross
  rw [Nat.xor_comm ((x >>> 3) &&& y)]
theorem diag (x : Nat) : cross x x = false := by simp [cross]

theorem adjoin {k : Nat} {g t : L} {x : Nat} (p : Has k t)
    (hx : x ∈ g) (sub : t ⊆ g) (ne : x ∉ t) (orth : ∀ y ∈ t, cross x y = false) :
    Has (k+1) g := by
  obtain ⟨w,b,n,l,a⟩ := p
  refine ⟨x::w,List.cons_subset.mpr ⟨hx,List.Subset.trans b sub⟩,
    List.nodup_cons.mpr ⟨fun u => ne (b u),n⟩,by simp [l],?_⟩
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl|h <;> rcases List.mem_cons.mp hj with rfl|h'
  · exact diag _
  · exact orth _ (b h')
  · rw [sym]; exact orth _ (b h)
  · exact a _ h _ h'

theorem found {k : Nat} {g : L} (h : findSet k g = true) : Has k g := by
  induction k generalizing g with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    rw [findSet] at h
    simp only [Bool.and_eq_true,List.any_eq_true] at h
    obtain ⟨_,x,hx,e⟩ := h
    apply adjoin (ih e) hx
    · exact fun _ hy => (List.mem_filter.mp hy).1
    · simp
    · intro y hy; have z := (List.mem_filter.mp hy).2; simp at z; exact z.2

variable {r : Nat}
theorem safeKeep {s : Sign} {cap : Bool} {g u : L} (h : Family cap s g)
    (bad : ¬ Has (r+1) g) {x : Nat} (hx : x ∈ g) (lo : 8 ≤ x)
    (sub : u ⊆ g) (n : u.Nodup) (ne : x ∉ u) : safe r cap u x = true := by
  simp only [safe,keep h hx lo sub n ne,true_and,Bool.true_and,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro e
  apply bad
  apply adjoin (found e) hx
  · exact fun _ hy => sub (List.mem_filter.mp hy).1
  · simp [ne]
  · intro y hy; simpa using (List.mem_filter.mp hy).2

def full (cap : Bool) (g : L) := cap = true → ∀ j < 7, 2 ≤ size g (j+1)

theorem space {cap : Bool} {g u t : L} (h : g.Nodup) (d : full cap g)
    (big : g ⊆ u ++ t) : room cap u t = true := by
  cases e : cap with
  | false => simp [room]
  | true =>
    simp only [room,Bool.not_true,Bool.false_or,List.all_eq_true,decide_eq_true_eq]
    intro j hj
    have b := ((h.subperm big).filter (fun y => y/8 == j+1)).length_le
    rw [List.filter_append,List.length_append] at b
    exact (d e j (List.mem_range.mp hj)).trans b

variable {cap : Bool} {s : Sign} {g u t p : L}

theorem alive (h : Family cap s g) (bad : ¬ Has (r+1) g) (d : full cap g)
    (k : Nat) (sub : u ⊆ g) (n : u.Nodup) (a : span g u t) (hp : clean s p) :
    cut r cap k u t p = false := by
  induction k generalizing t u p with
  | zero => rfl
  | succ k ih =>
    have big : g ⊆ u ++ t := by
      intro x hx
      by_cases e : x ∈ u
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (a x hx e).1
    have size := (h.unique.subperm big).length_le
    rw [List.length_append,h.length] at size
    rw [cut.eq_def]; dsimp only
    split
    · rfl
    next e =>
      have no : ¬ u.length + t.length < 19 := by omega
      simp only [space h.unique d big, no,decide_false,Bool.not_true,Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      cases t with
      | nil =>
        have b := (n.subperm sub).length_le
        rw [h.length] at b
        simp at size; omega
      | cons x xs =>
        by_cases take : x ∈ g ∧ x ∉ u
        · have su : x::u ⊆ g := by simp [List.cons_subset,take.1,sub]
          have nu := List.nodup_cons.mpr ⟨take.2,n⟩
          have b : span g (x::u) (xs.filter (safe r cap (x::u))) := by
            intro y hy ne
            have ok := safeKeep h bad hy (a y hy (fun v => ne (List.mem_cons_of_mem _ v))).2 su nu ne
            simp only [List.mem_cons,not_or] at ne
            obtain ⟨v,l⟩ := a y hy ne.2
            exact ⟨List.mem_filter.mpr ⟨(List.mem_cons.mp v).resolve_left ne.1,ok⟩,l⟩
          obtain ⟨q,eq,hq⟩ := accumulate hp (newRows h.diamonds take.1 sub)
          have r := ih su nu b hq
          simp [eq,r]
        · have b : span g u xs := by
            intro y hy ne
            obtain ⟨v,l⟩ := a y hy ne
            exact ⟨(List.mem_cons.mp v).resolve_left (by rintro rfl; exact take ⟨hy,ne⟩),l⟩
          simp [ih sub n b hp]

theorem force (h : Family cap s g) (d : full cap g)
    (sub : u ⊆ g) (n : u.Nodup) (low : ∀ x ∈ g, x ∉ u → 8 ≤ x)
    (check : close r cap u = true) : Has (r+1) g := by
  by_contra bad
  obtain ⟨p,e,hp⟩ := initOK h.diamonds sub
  have no : findSet (r+1) u ≠ true := by
    intro t
    obtain ⟨l,b,n',f,a⟩ := found t
    exact bad ⟨l,List.Subset.trans b sub,n',f,a⟩
  have pool : span g u ((List.range 64).filter fun x =>
      8 ≤ x && !u.contains x && safe r cap u x) := by
    intro x hx ne
    have l := low x hx ne
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (h.small _ hx),
      by simp [l,ne,safeKeep h bad hx l sub n ne]⟩,l⟩
  simp only [close,if_neg no,e,alive h bad d 65 sub n pool hp,Bool.false_eq_true] at check
#print axioms force
end Klein.Six
