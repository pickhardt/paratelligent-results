import WittBase
import Classification
import Normalize
namespace Klein.Seed
open Klein.Pf
theorem preserves {m : Nat} (h : table m = true) {x y : Nat} (a : x < 64) (b : y < 64) :
    ((act m x = act m y) ↔ x = y) ∧ cross (act m x) (act m y) = cross x y := by
  have t := List.all_eq_true.mp h x (List.mem_range.mpr a)
  simp only [Bool.and_eq_true] at t
  have r := List.all_eq_true.mp t.2 y (List.mem_range.mpr b)
  simp only [Bool.and_eq_true,beq_iff_eq] at r
  exact ⟨by rw [← beq_iff_eq, ← beq_iff_eq (a := x),r.1.1.1],r.1.2⟩


theorem congruent {f : Nat → Nat} (h : Witt.Isometry f) {x y : Nat} (a : x < 64) (b : y < 64) :
    (f x = f y ↔ x = y) ∧ cross (f x) (f y) = cross x y :=
  ⟨⟨h.inj x y a b,congrArg f⟩,h.form x y a b⟩

theorem isoTable {m : Nat} (h : table m = true) : Witt.Isometry (act m) := by
  have add (x y) (a : x < 64) (b : y < 64) :
      act m (x ^^^ y) = act m x ^^^ act m y := by
    have t := List.all_eq_true.mp h x (List.mem_range.mpr a)
    simp only [Bool.and_eq_true] at t
    have r := List.all_eq_true.mp t.2 y (List.mem_range.mpr b)
    simp only [Bool.and_eq_true,beq_iff_eq] at r
    exact r.1.1.2
  exact ⟨fun _ _ => Nat.lt_succ_of_le Nat.and_le_right,by simpa using add 0 0 (by decide) (by decide),
    fun _ _ a b => (preserves h a b).1.mp,add,fun _ _ a b => (preserves h a b).2⟩

def invert (f : Nat → Nat) (y : Nat) : Nat := ((List.range 64).find? (fun x => f x == y)).getD 0

theorem cancelIso {f : Nat → Nat} (h : Witt.Isometry f) {x : Nat} (a : x < 64) :
    invert f (f x) = x := by
  have e : ((List.range 64).find? (fun i => f i == f x)) ≠ none := by
    intro bad
    have t := List.find?_eq_none.mp bad x (List.mem_range.mpr a)
    simp at t
  unfold invert
  cases z : (List.range 64).find? (fun i => f i == f x) with
  | none => contradiction
  | some y =>
    exact (congruent h (List.mem_range.mp (List.mem_of_find?_eq_some z)) a).1.mp
      (by simpa using List.find?_some z)

theorem restore {g : List Nat} {f : Nat → Nat} (h : Witt.Isometry f)
    (a : ∀ i ∈ g, i < 64) (cover : Covered (g.map (f))) :
    ∃ ys : List Nat, ys.Perm g ∧ listed (ys.map (f)) := by
  obtain ⟨xs,p,l⟩ := cover
  refine ⟨xs.map (invert f),?_,?_⟩
  · have e : (g.map (f)).map (invert f) = g := by
      rw [List.map_map]
      calc
        _ = g.map id := List.map_congr_left (fun i hi => cancelIso h (a i hi))
        _ = g := by simp
    exact e ▸ p.map (invert f)
  · have e : (xs.map (invert f)).map (f) = xs := by
      rw [List.map_map]
      calc
        _ = xs.map id := by
          apply List.map_congr_left
          intro i hi
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (p.mem_iff.mp hi)
          simp [cancelIso h (a _ hx)]
        _ = xs := by simp
    rw [e]; exact l

theorem nod {xs : List Nat} {f : Nat → Nat} (a : (xs.map f).Nodup) : xs.Nodup :=
  List.Pairwise.of_map f (fun _ _ ne eq => ne (congrArg f eq)) a

theorem isoBack {f : Nat → Nat} {xs c : List Nat} (h : Witt.Isometry f)
    (a : ∀ i ∈ xs, i < 64) (u : iso (xs.map (f)) c = true) : iso xs c = true := by
  have e : adj (xs.map (f)) = adj xs := by
    unfold adj
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,List.map_map]
    exact List.map_congr_left (fun j hj => (congruent h (a i hi) (a j hj)).2)
  simp only [iso,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.length_map,e] at u ⊢
  exact ⟨⟨⟨u.1.1.1,nod u.1.1.2⟩,u.1.2⟩,u.2⟩

theorem sevenBack {f : Nat → Nat} {xs : List Nat} (h : Witt.Isometry f)
    (a : ∀ i ∈ xs, i < 64) (u : independent7 (xs.map (f)) = true) :
    independent7 xs = true := by
  simp only [independent7,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.length_map,
    List.all_map, List.all_eq_true,Function.comp_apply] at u ⊢
  refine ⟨⟨u.1.1,nod u.1.2⟩,?_⟩
  intro i hi j hj
  rw [← (congruent h (a i hi) (a j hj)).2]
  exact u.2 i hi j hj

set_option maxHeartbeats 5000000
theorem classifyMoved {f : Nat → Nat} (hM : Witt.Isometry f) {xs : List Nat} {M : Matrix}
    (input : listed (xs.map (f))) (ind : NoSeven xs) (a : Signed xs M) (v : AllEight xs M) :
    Result xs := by
  unfold Result
  rw [← casesNamed.1,← casesNamed.2.1,← casesNamed.2.2]
  rcases input with h|h|h|h|h|h
  · exact Or.inl ⟨isoBack hM a.labels (List.all_eq_true.mp leaves0_ok _ h),⟨_,_,layouts.1⟩,
      fun _ _ => Signed.unique C0.rigid⟩
  · exact Or.inr (Or.inl ⟨isoBack hM a.labels (List.all_eq_true.mp leaves1_ok _ h),⟨_,_,layouts.2.1⟩,
      fun _ _ => Signed.unique C1.rigid⟩)
  · exact Or.inr (Or.inr ⟨isoBack hM a.labels (List.all_eq_true.mp leaves2_ok _ h),⟨_,_,layouts.2.2⟩,
      fun _ _ => Signed.unique C2.rigid⟩)
  · have e : iso xs C7.g = true := isoBack hM a.labels (List.all_eq_true.mp leaves7_ok _ h)
    obtain ⟨N,b,d⟩ := transport e (by simp [C7.g]) a v
    exact (C7.excluded _ (b.toRank d)).elim
  · have e : iso xs C8.g = true := isoBack hM a.labels (List.all_eq_true.mp leaves8_ok _ h)
    obtain ⟨N,b,d⟩ := transport e (by simp [C8.g]) a v
    exact (C8.excluded _ (b.toRank d)).elim
  · exact (ind (xs.take 7) (fun _ hi => List.mem_of_mem_take hi)
      (sevenBack hM (fun i hi => a.labels i (List.mem_of_mem_take hi)) (by
        rw [List.map_take]; exact List.all_eq_true.mp leaves9_ok _ h))).elim

theorem classifyIsometry {f : Nat → Nat} (hm : Witt.Isometry f) {g : List Nat} {M : Matrix}
    (cover : Covered (g.map (f))) (ind : NoSeven g) (a : Signed g M) (v : AllEight g M) :
    Classified g := by
  obtain ⟨xs,perm,h⟩ := restore hm a.labels cover
  have mem : ∀ i ∈ xs, i ∈ g := fun _ hi => perm.mem_iff.mp hi
  have nod : NoSeven xs := fun t sub => ind t (fun i hi => mem i (sub i hi))
  have m : Signed xs M := ⟨fun i hi => a.labels i (mem i hi),
    fun i hi j hj => a.skew i (mem i hi) j (mem j hj),
    fun i hi j hj => a.support i (mem i hi) j (mem j hj)⟩
  exact ⟨xs,perm,classifyMoved hm h nod m (fun t ht sub => v t ht (fun i hi => mem i (sub i hi)))⟩

#print axioms classifyIsometry

theorem classifyRelabeled {m : Nat} (hm : table m = true) {g : List Nat} {M : Matrix}
    (cover : Covered (g.map (act m))) (ind : NoSeven g) (a : Signed g M) (v : AllEight g M) :
    Classified g := classifyIsometry (isoTable hm) cover ind a v
end Klein.Seed

