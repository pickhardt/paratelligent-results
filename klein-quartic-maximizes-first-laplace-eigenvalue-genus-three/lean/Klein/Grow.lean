import Mathlib.Tactic.NormNum
import SeedChecks
import Unmarked
import Witt
import SmallSets
namespace Klein.Six
open Pf Search Seed
set_option maxHeartbeats 2500000

theorem forgetFive {m} (h : Five.table5 m = true) : Four.table4 m = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have a := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true] at a ⊢
  exact ⟨a.1.1,a.2⟩

theorem change {m} (h : Four.table4 m = true) : Witt.Isometry (act m) := by
  have pair (x y) (a : x < 64) (b : y < 64) :=
    let t := List.all_eq_true.mp h x (List.mem_range.mpr a)
    List.all_eq_true.mp ((Bool.and_eq_true _ _ ▸ t : _ ∧ _).2) y (List.mem_range.mpr b)
  simp only [Bool.and_eq_true,beq_iff_eq] at pair
  refine ⟨fun _ _ => Nat.lt_succ_of_le Nat.and_le_right,?_,?_,
    fun x y a b => (pair x y a b).1.1.2,fun x y a b => (pair x y a b).1.2⟩
  · simpa using (pair 0 0 (by decide) (by decide)).1.1.2
  · intro x y a b e
    have q := (pair x y a b).1.1.1
    simpa [e] using q.symm

theorem mappedBound {m v} (h : Four.table4 m = true) (b : bounded v) :
    bounded (v.map (act m)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have by' := b _ hy
  have t := List.all_eq_true.mp h y (List.mem_range.mpr by'.2)
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  refine ⟨?_,(change h).bound _ by'.2⟩
  by_contra! lt
  have bad : y/8 ≠ 0 := by omega
  have z : act m y / 8 = 0 := by omega
  have eq := t.1
  simp [bad,z] at eq

theorem tight {v : L} (b : bounded v) (c : capped v) (l : v.length = 14) :
    ∀ j < 7, 2 ≤ size v (j+1) := by
  intro j hj
  have e := partition v b
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  have c6 := c 6
  have c7 := c 7
  have r : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega

theorem runStep {u v w : L} {m r : Nat} {cap : Bool} {ws : List L}
    (h : System (u ++ v)) (small : ∀ i ∈ u, i < 8) (b : bounded v)
    (t : Four.table4 m = true) (perm : (u.map (act m)).Perm u)
    (lim : cap = true → capped (v.map (act m)) ∧ v.length = 14)
    (mem : w ∈ ws) (sub : w ⊆ v.map (act m)) (ok : Done r cap u ws) :
    Has (r+1) (u ++ v) := by
  let a := v.map (act m)
  have ba : bounded a := mappedBound t b
  have p : (u ++ a).Perm ((u ++ v).map (act m)) := by
    rw [List.map_append]; exact perm.symm.append_right _
  have hh := (h.map (change t)).reorder p
  have same (q : Nat) (pos : 0 < q) : size (u ++ a) q = size a q := by
    have e : (u.filter fun x => x/8 == q) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hu,hq⟩ := List.mem_filter.mp hi
      have z := small _ hu
      have eq := beq_iff_eq.mp hq
      omega
    simp [size,bucket,List.filter_append,e]
  have d : full cap (u ++ a) := by
    intro c j hj
    rw [same _ (by omega)]
    exact tight ba (lim c).1 (by simp [a,(lim c).2]) j hj
  obtain ⟨s,fam⟩ := hh.family (cap:=cap) (fun c q pos => by
    rw [same _ pos]; exact (lim c).1 q)
  apply pullSet h (change t) p.subset
  obtain ⟨nd,cert⟩ := ok w mem
  apply force fam d _ nd _ cert
  · exact List.append_subset.mpr ⟨fun _ hi => List.mem_append_left _ hi,
      fun _ hi => List.mem_append_right _ (sub hi)⟩
  · intro x hx ne
    exact (ba _ ((List.mem_append.mp hx).resolve_left
      (fun e => ne (List.mem_append_left _ e)))).1

theorem stage3 (z : Bool) {v : L} (h : System (Three.base3 z ++ v)) :
    Has 4 (Three.base3 z ++ v) := by
  have l : (Three.base3 z).length = 3 := by cases z <;> rfl
  have sm : ∀ i ∈ Three.base3 z, i < 8 := by cases z <;> decide
  by_contra no
  have b := extraBound l sm h no
  have n := h.count
  rw [List.length_append,l] at n
  obtain ⟨m,t,p,w,mem,sub⟩ := Three.normalize b (by omega)
    (List.nodup_append.mp h.unique).2.1 h.triangles
  exact no (runStep h sm b t p (fun e => by contradiction) mem sub (threeDone z))

theorem stage4 (z : Bool) {v : L} (h : System (Four.base4 z ++ v)) :
    Has 5 (Four.base4 z ++ v) := by
  have l : (Four.base4 z).length = 4 := by cases z <;> rfl
  have sm : ∀ i ∈ Four.base4 z, i < 8 := by cases z <;> decide
  by_contra no
  have b := extraBound l sm h no
  have n := h.count
  rw [List.length_append,l] at n
  obtain ⟨m,t,p,w,mem,sub⟩ := Four.normalize b (by omega)
    (List.nodup_append.mp h.unique).2.1 h.triangles
  exact no (runStep h sm b t p (fun e => by contradiction) mem sub (fourDone z))

theorem stage5 {v : L} (h : System (Five.base5 ++ v)) :
    Has 6 (Five.base5 ++ v) := by
  have sm : ∀ i ∈ Five.base5, i < 8 := by decide
  by_contra no
  have b := extraBound (show Five.base5.length = 5 from rfl) sm h no
  have n : v.length = 14 := by have e := h.count; simp [Five.base5] at e; omega
  obtain ⟨m,t,p,c⟩ := Five.normalize b n (List.nodup_append.mp h.unique).2.1 h.triangles
  rcases c with ⟨w,mem,sub⟩|⟨cap,w,mem,sub⟩
  · exact no (runStep h sm b (forgetFive t) p (fun e => by contradiction) mem sub fiveDone)
  · exact no (runStep h sm b (forgetFive t) p (fun _ => ⟨cap,n⟩) mem sub cappedFiveDone)

theorem advance {g u xs : L} {n : Nat} {f : Nat → Nat} (h : System g) (sub : xs ⊆ g)
    (nd : xs.Nodup) (hf : Witt.Isometry f) (p : (xs.map f).Perm u)
    (step : ∀ {v : L}, System (u ++ v) → Has n (u ++ v)) : Has n g := by
  have d := nd.map_on (f:=f) (fun i hi j hj => hf.inj _ _ (h.bounds _ (sub hi)).2 (h.bounds _ (sub hj)).2)
  obtain ⟨v,r,a⟩ := splitOff (h.map hf) (p.nodup_iff.mp d)
    (List.Subset.trans p.symm.subset (List.map_subset _ sub))
  exact pullSet h hf r.subset (step a)

theorem four {g : L} (h : System g) : Has 4 g := by
  obtain ⟨xs,b,d,n,a⟩ := getTripleDirect h.unique h.count h.bounds
  obtain ⟨f,hf,p|p⟩ := Witt.normalizeThree d n (fun _ i => h.bounds _ (b i)) a
  · exact advance h b d hf p (stage3 true)
  · exact advance h b d hf p (stage3 false)

theorem five {g : L} (h : System g) : Has 5 g := by
  obtain ⟨xs,b,d,n,a⟩ := four h
  obtain ⟨f,hf,p|p⟩ := Witt.normalizeFour d n (fun _ i => h.bounds _ (b i)) a
  · exact advance h b d hf p (stage4 false)
  · exact advance h b d hf p (stage4 true)

theorem six {g : L} (h : System g) : Has 6 g := by
  obtain ⟨xs,b,d,n,a⟩ := five h
  obtain ⟨f,hf,p⟩ := Witt.normalizeFive d n (fun _ i => h.bounds _ (b i)) a
  exact advance h b d hf p stage5
#print axioms six
end Klein.Six
