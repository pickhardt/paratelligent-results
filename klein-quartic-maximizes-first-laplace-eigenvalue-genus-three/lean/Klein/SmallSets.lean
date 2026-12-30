import SixProof
namespace Klein.Six
open Pf Search

/-- A symplectic spread of the six-bit vector space, with the origin
removed. One member is the vertical subspace. The other eight are
graphs of symmetric binary matrices. Only coverage and orthogonality
will be needed. -/
def spread : List L :=
  [[8,16,24,32,40,48,56],
   [1,2,3,4,5,6,7],
   [33,18,51,12,45,30,63],
   [17,26,11,36,53,62,47],
   [49,10,59,44,29,38,23],
   [9,34,43,52,61,22,31],
   [41,50,27,60,21,14,39],
   [25,58,35,20,13,46,55],
   [57,42,19,28,37,54,15]]

def orthogonal (c : L) := c.all fun i => c.all fun j => !cross i j

theorem spreadCheck : spread.all orthogonal = true ∧
    (List.range 64).all (fun x => x == 0 || spread.any (fun c => c.contains x)) = true :=
  by decide +kernel

/-- Any independent list of k or more vertices contains a k-subset. -/
theorem selectSet {g t : L} {k : Nat} (sub : t ⊆ g) (n : t.Nodup)
    (atLeast : k ≤ t.length) (h : ∀ x ∈ t, ∀ y ∈ t, cross x y = false) : Has k g := by
  refine ⟨t.take k,fun _ hi => sub (List.mem_of_mem_take hi),
    n.sublist (List.take_sublist _ _),by simp [Nat.min_eq_left atLeast],?_⟩
  exact fun x hx y hy => h x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy)

theorem capacity {g : L} (n : g.Nodup) (no : ¬Has 3 g)
    (cs : List L) (good : cs.all orthogonal = true) :
    (cs.flatMap (fun c => g.filter c.contains)).length ≤ 2 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at good
    specialize ih good.2
    have lim : (g.filter c.contains).length ≤ 2 := by
      apply Nat.le_of_not_gt
      intro gt
      apply no
      apply selectSet (fun _ hx => (List.mem_filter.mp hx).1)
        (n.sublist List.filter_sublist) gt
      intro x hx y hy
      have a := good.1
      simp only [orthogonal,List.all_eq_true,Bool.not_eq_true'] at a
      exact a x (List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
        y (List.contains_iff_mem.mp (List.mem_filter.mp hy).2)
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- The independent triple is forced before the geometric restrictions
are used. Nine independent classes can hold at most eighteen vertices
if every class has size at most two in the chosen configuration. -/
theorem getTripleDirect {g : L} (ng : g.Nodup) (len : g.length = 19)
    (r : ∀ x ∈ g, 0 < x ∧ x < 64) : Has 3 g := by
  apply Classical.byContradiction
  intro no
  have sub : g ⊆ spread.flatMap (fun c => g.filter c.contains) := by
    intro x hx
    obtain ⟨p,b⟩ := r x hx
    have e := List.all_eq_true.mp spreadCheck.2 x (List.mem_range.mpr b)
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at e
    obtain ⟨c,hc,t⟩ := e.resolve_left (Nat.ne_of_gt p)
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_filter.mpr ⟨hx,t⟩⟩
  have q := (ng.subperm sub).length_le.trans (capacity ng no spread spreadCheck.1)
  rw [len] at q
  exact (by decide : ¬ 19 ≤ 2 * spread.length) q

theorem getPair {g : L} (ng : g.Nodup) (len : g.length = 19)
    (r : ∀ x ∈ g, 0 < x ∧ x < 64) : Has 2 g := by
  obtain ⟨t,a,n,l,h⟩ := getTripleDirect ng len r
  exact selectSet a n (by omega) h

theorem getTriple {g : L} (ng : g.Nodup) (len : g.length = 19)
    (r : ∀ x ∈ g, 0 < x ∧ x < 64) (_sub : [1,2] ⊆ g) : Has 3 g :=
  getTripleDirect ng len r

#print axioms getTripleDirect
end Klein.Six
