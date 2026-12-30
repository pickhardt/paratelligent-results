import Unmarked
import Branches
import Completeness
import Census
namespace Klein.Search
open Pf Seed
set_option maxHeartbeats 2500000
theorem intoBase : maps.all (fun m => (base.map (act m)).isPerm base) = true := by decide +kernel

theorem moveSigns {xs : L} {m : Nat} (hm : table m = true)
    {A : Matrix} (a : Signed xs A)
    (d : ∀ i ∈ xs, ∀ j ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs,
      cross i j = true → cross c i = true → cross c j = true →
      cross z i = true → cross z j = true → cross c z = false →
      A c i * A c j = A z i * A z j) :
    ∃ s, Diamonds s (xs.map (act m)) := by
  obtain ⟨B,b,l⟩ := Six.translate (isoTable hm) a d
  exact ⟨_,Six.bits b l⟩

def lowPart (g : L) := ∀ x ∈ g, x ∉ base → 8 ≤ x

theorem moved {u : L} {m : Nat} {cap : Bool} (r : Restrictions u) (b : bounded u)
    (mem : m ∈ maps) (lim : cap = true → capped (u.map (act m))) :
    (∃ s, Family cap s ((base ++ u).map (act m))) ∧
    base ⊆ (base ++ u).map (act m) ∧ lowPart ((base ++ u).map (act m)) := by
  have hm := List.all_eq_true.mp checked m mem
  have perm := List.isPerm_iff.mp (List.all_eq_true.mp intoBase m mem)
  have small (x : Nat) (hx : x ∈ base ++ u) : x < 64 := by
    rcases List.mem_append.mp hx with v|v
    · simp [base] at v; omega
    · exact (b x v).2
  have nd : (base ++ u).Nodup :=
    List.Nodup.append (by decide) r.distinct (fun {x} hx => r.separate x hx)
  obtain ⟨A,a,d⟩ := r.diamonds
  obtain ⟨s,hs⟩ := moveSigns hm a d
  refine ⟨⟨s,?_,?_,?_,?_,?_,hs⟩,?_,?_⟩
  · simp [base,r.count]
  · exact nd.map_on (fun i hi j hj => (preserves hm (small i hi) (small j hj)).1.mp)
  · intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.lt_succ_of_le Nat.and_le_right
  · intro i hi j hj ij z
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp z
    have xx := small x hx
    have yy := small y hy
    have t := List.all_eq_true.mp hm x (List.mem_range.mpr xx)
    simp only [Bool.and_eq_true] at t
    have v := List.all_eq_true.mp t.2 y (List.mem_range.mpr yy)
    simp only [Bool.and_eq_true,beq_iff_eq] at v
    have zz : x ^^^ y < 64 := Nat.xor_lt_two_pow (n:=6) xx yy
    have ew := (preserves hm (small w hw) zz).1.mp (eq.trans v.1.1.2.symm)
    exact r.triangles x hx y hy (v.1.2.symm.trans ij) (ew ▸ hw)
  · intro e p pos
    have zero : (base.filter (fun y => y/8 == p)) = [] := by
      have f : 0 ≠ p := by omega
      simp [base,List.filter_cons,f]
    rw [List.map_append,List.filter_append]
    have z := (perm.filter (fun y => y/8 == p)).length_eq
    rw [List.length_append,z,zero,List.length_nil,Nat.zero_add]
    exact lim e p
  · rw [List.map_append]
    exact fun _ h => List.mem_append_left _ (perm.mem_iff.mpr h)
  · intro x hx ne
    rw [List.map_append] at hx
    rcases List.mem_append.mp hx with v|v
    · exact (ne (perm.mem_iff.mp v)).elim
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
    have lo := b y hy
    have t := List.all_eq_true.mp hm y (List.mem_range.mpr lo.2)
    simp only [Bool.and_eq_true,beq_iff_eq] at t
    have bad : y/8 ≠ 0 := by omega
    have e := t.1.1
    by_contra z
    have f : act m y / 8 = 0 := by omega
    simp [bad,f] at e

theorem hit {g : L} {b : Bool} {s : Sign} {u : L}
    (h : Family b s g) (sub : u ⊆ g) (n : u.Nodup) (low : lowPart g)
    (a : base ⊆ u) (check : included b u = true) : Covered g := by
  obtain ⟨w,hw,p⟩ := completeRun h sub n (fun i hi ne => low i hi (fun t => ne (a t)))
  obtain ⟨z,hz,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp check w hw)
  refine ⟨z,(List.isPerm_iff.mp q).trans p,?_⟩
  simpa only [archive,List.mem_append,or_assoc,listed] using hz

/-- This implication uses no native computation. The four explicit Boolean
equalities are discharged in the separate Replay module. -/
theorem ofRuns (one : included false g1 = true) (two : included false g2 = true)
    (three : included true g3 = true) (four : included true g4 = true) : Exhaustion := by
  intro u r b m mem starts
  have up : u.map (act m) ⊆ (base ++ u).map (act m) := by
    rw [List.map_append]; exact fun _ h => List.mem_append_right _ h
  rcases starts with a | ⟨lim,a⟩
  · obtain ⟨⟨s,h⟩,sub,low⟩ := moved (cap:=false) r b mem (by simp)
    simp only [triple,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at a
    rcases a with ⟨⟨x,y⟩,z⟩|⟨⟨x,y⟩,z⟩
    · apply hit h _ (by decide) low (by decide) one
      change base ++ [8,10,12] ⊆ _
      exact List.append_subset.mpr ⟨sub,by simp only [List.nil_subset, and_true, List.cons_subset,up x,up y,up z]⟩
    · apply hit h _ (by decide) low (by decide) two
      change base ++ [24,27,28] ⊆ _
      exact List.append_subset.mpr ⟨sub,by simp only [List.nil_subset, and_true, List.cons_subset,up x,up y,up z]⟩
  · obtain ⟨⟨s,h⟩,sub,low⟩ := moved (cap:=true) r b mem (fun _ => lim)
    simp only [pair,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at a
    rcases a with ⟨x,y|y⟩
    · apply hit h _ (by decide) low (by decide) three
      change base ++ [24,27] ⊆ _
      exact List.append_subset.mpr ⟨sub,by simp only [List.nil_subset, and_true, List.cons_subset,up x,up y]⟩
    · apply hit h _ (by decide) low (by decide) four
      change base ++ [24,31] ⊆ _
      exact List.append_subset.mpr ⟨sub,by simp only [List.nil_subset, and_true, List.cons_subset,up x,up y]⟩

#print axioms ofRuns
end Klein.Search
