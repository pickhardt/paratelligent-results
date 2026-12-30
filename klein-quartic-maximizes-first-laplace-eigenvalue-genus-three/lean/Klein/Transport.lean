import Expansion
import Leaf
namespace Klein.Pf
set_option maxHeartbeats 2500000
theorem eraseMap (f : Nat → Nat) (l : List Nat) (i : Nat) :
    (l.map f).eraseIdx i = (l.eraseIdx i).map f := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [ih]

theorem pf_map (k : Nat) (l : List Nat) (f : Nat → Nat) (M : Matrix) :
    pf k (l.map f) M = pf k l (fun i j => M (f i) (f j)) := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons,pf,pf,List.zipIdx_map,List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨y,j⟩ _
      simp only [Function.comp_apply,Prod.map, id_eq,eraseMap,ih]

/-- The homological input on the original labels only. Repeated indices are
allowed, as they give repeated rows and columns in the Pfaffian. -/
def AllEight (g : List Nat) (M : Matrix) : Prop :=
  ∀ t : List Nat, t.length = 8 → (∀ i ∈ t, i ∈ g) → pf 4 t M = 0

theorem pull {xs c : List Nat} (e : iso xs c = true) :
    ∃ f : Nat → Nat, (∀ i ∈ c, f i ∈ xs) ∧
      ∀ i ∈ c, ∀ j ∈ c, cross (f i) (f j) = cross i j := by
  simp only [iso,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  have len := e.1.1.1
  have a := e.2
  unfold adj at a
  have h (i : Nat) : ∃ k : Nat, i ∈ c → c[k]? = some i := by
    by_cases hi : i ∈ c
    · obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hi
      exact ⟨k, fun _ => by rw [List.getElem?_eq_getElem hk, he]⟩
    · exact ⟨0,fun u => (hi u).elim⟩
  let k := fun i => Classical.choose (h i)
  have pick (i : Nat) (hi : i ∈ c) : c[k i]? = some i :=
    Classical.choose_spec (h i) hi
  let f := fun i => xs.getD (k i) 0
  have fetch (i : Nat) (hi : i ∈ c) : xs[k i]? = some (f i) := by
    have lt := (List.getElem?_eq_some_iff.mp (pick i hi)).choose
    have u : k i < xs.length := by rw [len]; exact lt
    simp [f,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u]
  refine ⟨f, fun i hi => List.mem_of_getElem? (fetch i hi), ?_⟩
  intro i hi j hj
  have row := congrArg (fun l : List (List Bool) => l[k i]?) a
  simp only [List.getElem?_map,fetch i hi,pick i hi,Option.map_some,Option.some.injEq] at row
  have rr : xs.map (cross (f i)) = c.map (cross i) := Option.some.inj row
  have cell := congrArg (fun l : List Bool => l[k j]?) rr
  simp only [List.getElem?_map,fetch j hj,pick j hj] at cell
  exact Option.some.inj cell

theorem transport {xs c : List Nat} {M : Matrix} (e : iso xs c = true)
    (bounds : ∀ i ∈ c, i < 64) (m : Signed xs M) (v : AllEight xs M) :
    ∃ N, Signed c N ∧ Vanishes c N := by
  obtain ⟨f,sub,same⟩ := pull e
  refine ⟨fun i j => M (f i) (f j), ⟨bounds,?_,?_⟩,?_⟩
  · exact fun i hi j hj => m.skew _ (sub _ hi) _ (sub _ hj)
  · intro i hi j hj
    rw [← same i hi j hj]
    exact m.support _ (sub _ hi) _ (sub _ hj)
  · intro t ht _ hs
    rw [← pf_map]
    apply v _ (by simp [ht])
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact sub i (hs i hi)
end Klein.Pf
