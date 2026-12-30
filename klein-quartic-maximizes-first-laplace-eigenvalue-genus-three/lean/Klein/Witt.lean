import WittScan
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

namespace Klein.Witt
open Klein.Pf
set_option maxHeartbeats 1000000

structure Independent (xs : List Nat) : Prop where
  nodup : xs.Nodup
  range : ∀ x ∈ xs, 0 < x ∧ x < 64
  disjoint : ∀ x ∈ xs, ∀ y ∈ xs, cross x y = false

theorem Independent.map {xs : List Nat} {f : Nat → Nat}
    (h : Independent xs) (a : Isometry f) : Independent (xs.map f) := by
  refine ⟨h.nodup.map_on (fun x hx y hy => a.inj x y (h.range x hx).2 (h.range y hy).2),?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨p,t⟩ := h.range x hx
    exact ⟨a.pos x p t,a.bound x t⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    rw [a.form x y (h.range x hx).2 (h.range y hy).2]
    exact h.disjoint x hx y hy

theorem selectAt {xs fixed : List Nat} {t : Nat}
    (h : Independent xs) (avail : ∃ x ∈ xs, t ≤ x) (small : t < 64)
    (chosen : fixed ⊆ xs) (check : extendCheck fixed t = true) :
    ∃ f : Nat → Nat, Isometry f ∧ t :: fixed ⊆ xs.map f := by
  obtain ⟨x,hx,large⟩ := avail
  have smallx := (h.range x hx).2
  have ortho : fixed.all (fun y => !cross x y) = true :=
    List.all_eq_true.mpr (fun y hy => by simp [h.disjoint x hx y (chosen hy)])
  have ok := List.all_eq_true.mp check x (List.mem_range.mpr smallx)
  simp only [ortho,decide_eq_true large,Bool.and_self,Bool.not_true,Bool.false_or] at ok
  obtain ⟨u,hu,m⟩ := List.any_eq_true.mp ok
  have us := List.mem_range.mp hu
  have bd : ∀ v ∈ directions x t u, v < 64 := by
    simp only [directions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨Nat.xor_lt_two_pow (n:=6) smallx us,Nat.xor_lt_two_pow (n:=6) us small⟩
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at m
  refine ⟨_,wordIsometry bd,?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|mem
  · exact List.mem_map.mpr ⟨x,hx,m.1⟩
  · exact List.mem_map.mpr ⟨z,chosen mem,m.2 z mem⟩

theorem select {xs fixed : List Nat} {t : Nat}
    (h : Independent xs) (count : t ≤ xs.length) (small : t < 64) (positive : 0 < t)
    (chosen : fixed ⊆ xs) (check : extendCheck fixed t = true) :
    ∃ f : Nat → Nat, Isometry f ∧ t :: fixed ⊆ xs.map f := by
  have avail : ∃ x ∈ xs, t ≤ x := by
    apply Classical.byContradiction
    intro bad
    have s : xs ⊆ List.range t := by
      intro x hx
      exact List.mem_range.mpr (Nat.lt_of_not_ge (fun e => bad ⟨x,hx,e⟩))
    have sn : (0::xs).Nodup := List.nodup_cons.mpr
      ⟨fun e => Nat.lt_irrefl _ (h.range 0 e).1,h.nodup⟩
    have ss : (0::xs) ⊆ List.range t :=
      List.cons_subset.mpr ⟨List.mem_range.mpr positive,s⟩
    have lt := (sn.subperm ss).length_le
    rw [List.length_range,List.length_cons] at lt
    omega
  exact selectAt h avail small chosen check

theorem flattenBasis {xs : List Nat} (h : Independent xs) (n : 4 ≤ xs.length) :
    ∃ f : Nat → Nat, Isometry f ∧ [4,2,1] ⊆ xs.map f ∧ xs.map f ⊆ allLow := by
  obtain ⟨f,a,u⟩ := select h (by omega) (by decide) (by decide) (by simp) step1
  obtain ⟨g,b,v⟩ := select (h.map a) (by simp; omega) (by decide) (by decide) u step2
  obtain ⟨k,c,w⟩ := select ((h.map a).map b) (by simpa using n) (by decide) (by decide) v step4
  refine ⟨_,c.comp (b.comp a),?_⟩
  rw [← List.map_map,←List.map_map]
  refine ⟨w,?_⟩
  have d := ((h.map a).map b).map c
  intro x hx
  obtain ⟨pos,bnd⟩ := d.range x hx
  have e := List.all_eq_true.mp lowBits x (List.mem_range.mpr bnd)
  simp [d.disjoint x hx 1 (w (by simp)),d.disjoint x hx 2 (w (by simp)),
    d.disjoint x hx 4 (w (by simp))] at e
  simp [allLow]
  omega

theorem missing {xs : List Nat} (n : xs.length < 7) : ∃ x ∈ allLow, x ∉ xs := by
  apply Classical.byContradiction
  intro no
  have sub : allLow ⊆ xs := by
    intro x hx
    exact Classical.byContradiction (fun ne => no ⟨x,hx,ne⟩)
  have l := ((show allLow.Nodup by decide).subperm sub).length_le
  change 7 ≤ xs.length at l
  omega

theorem finish {xs target : List Nat} {ws : List (List Nat)} {f : Nat → Nat}
    {x y : Nat} (h : Independent xs) (n : xs.length = target.length)
    (a : Isometry f) (sub : xs.map f ⊆ allLow)
    (noX : x ∉ xs.map f) (noY : y ∉ xs.map f) (ok : fill ws target x y = true) :
    ∃ g : Nat → Nat, Isometry g ∧ (xs.map g).Perm target := by
  obtain ⟨w,_,e⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at e
  have b := wordIsometry e.1
  refine ⟨_,b.comp a,?_⟩
  rw [← List.map_map]
  have z : (xs.map f).map (applyWord w) ⊆ target := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    rcases e.2 u (sub hu) with (rfl|rfl)|r
    · exact (noX hu).elim
    · exact (noY hu).elim
    · exact r
  exact (((h.map a).map b).nodup.subperm z).perm_of_length_le (by simp [n])

/-- Every independent six in the six-bit label space admits the prescribed marking. -/
theorem normalize {xs : List Nat} (n : xs.Nodup) (l : xs.length = 6)
    (r : ∀ x ∈ xs, 0 < x ∧ x < 64) (h : ∀ x ∈ xs, ∀ y ∈ xs, cross x y = false) :
    ∃ f : Nat → Nat, Isometry f ∧ (xs.map f).Perm [1,2,3,4,5,6] := by
  have fam : Independent xs := ⟨n,r,h⟩
  obtain ⟨f,a,_,sub⟩ := flattenBasis fam (by omega)
  obtain ⟨x,hx,no⟩ := missing (xs:=xs.map f) (by simp [l])
  exact finish fam l a sub no no (List.all_eq_true.mp toSix x hx)

/-- The corresponding normalization of five labels needs no assumption that
the given list can be extended by another independent label. -/
theorem normalizeFive {xs : List Nat} (n : xs.Nodup) (l : xs.length = 5)
    (r : ∀ x ∈ xs, 0 < x ∧ x < 64) (h : ∀ x ∈ xs, ∀ y ∈ xs, cross x y = false) :
    ∃ f : Nat → Nat, Isometry f ∧ (xs.map f).Perm [1,2,3,4,5] := by
  have fam : Independent xs := ⟨n,r,h⟩
  obtain ⟨f,a,_,sub⟩ := flattenBasis fam (by omega)
  obtain ⟨x,hx,no⟩ := missing (xs:=xs.map f) (by simp [l])
  obtain ⟨y,hy,ne⟩ := missing (xs:=x::xs.map f) (by simp [l])
  simp only [List.mem_cons,not_or] at ne
  have q := List.all_eq_true.mp (List.all_eq_true.mp toFive x hx) y hy
  have e : fill words5 [1,2,3,4,5] x y = true := by simpa [Ne.symm ne.1] using q
  exact finish fam l a sub no ne.2 e

/-- The fourth element either sums with two basis vectors to zero or
is the sum of all three. Coordinate interchanges normalize the first case. -/
theorem normalizeFour {xs : List Nat} (n : xs.Nodup) (l : xs.length = 4)
    (r : ∀ x ∈ xs, 0 < x ∧ x < 64) (h : ∀ x ∈ xs, ∀ y ∈ xs, cross x y = false) :
    ∃ f : Nat → Nat, Isometry f ∧
      ((xs.map f).Perm [1,2,3,4] ∨ (xs.map f).Perm [1,2,4,7]) := by
  have fam : Independent xs := ⟨n,r,h⟩
  obtain ⟨f,a,basis,sub⟩ := flattenBasis fam (by omega)
  have four : ∃ x ∈ xs.map f, x ∉ [4,2,1] := by
    apply Classical.byContradiction
    intro e
    have s : xs.map f ⊆ [4,2,1] := fun _ hx =>
      Classical.byContradiction (fun ne => e ⟨_,hx,ne⟩)
    have d := ((fam.map a).nodup.subperm s).length_le
    simp [l] at d
  obtain ⟨x,hx,ne⟩ := four
  have d := List.nodup_cons.mpr ⟨ne,show [4,2,1].Nodup by decide⟩
  have p := ((d.subperm (List.cons_subset.mpr ⟨hx,basis⟩)).perm_of_length_le
    (by simp [l])).symm
  have changeBasis {w : List Nat} (bd : ∀ v ∈ w, v < 64)
      (e : ([x,4,2,1].map (applyWord w)).isPerm [1,2,3,4] = true) :
      ∃ g : Nat → Nat, Isometry g ∧ (xs.map g).Perm [1,2,3,4] := by
    refine ⟨_,(wordIsometry bd).comp a,?_⟩
    rw [← List.map_map]
    exact (p.map _).trans (List.isPerm_iff.mp e)
  have q := sub hx
  simp [allLow] at q ne
  have cases : x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact ⟨_,a,Or.inl (p.trans (by decide))⟩
  · obtain ⟨g,b,t⟩ := changeBasis (w:=[2,32,34,4,16,20,2,32,34]) (by simp) (by decide +kernel)
    exact ⟨g,b,Or.inl t⟩
  · obtain ⟨g,b,t⟩ := changeBasis (w:=[1,32,33,4,8,12,1,32,33]) (by simp) (by decide +kernel)
    exact ⟨g,b,Or.inl t⟩
  · exact ⟨_,a,Or.inr (p.trans (by decide))⟩

/-- For three independent vertices, the labels span a two-dimensional
or three-dimensional vector space. -/
theorem normalizeThree {xs : List Nat} (n : xs.Nodup) (l : xs.length = 3)
    (r : ∀ x ∈ xs, 0 < x ∧ x < 64) (h : ∀ x ∈ xs, ∀ y ∈ xs, cross x y = false) :
    ∃ f : Nat → Nat, Isometry f ∧
      ((xs.map f).Perm [1,2,3] ∨ (xs.map f).Perm [1,2,4]) := by
  have fam : Independent xs := ⟨n,r,h⟩
  obtain ⟨f,a,u⟩ := select fam (by omega) (by decide) (by decide) (by simp) step1
  obtain ⟨g,b,v⟩ := select (fam.map a) (by simp; omega) (by decide) (by decide) u step2
  have m := (fam.map a).map b
  by_cases avail : ∃ x ∈ (xs.map f).map g, 4 ≤ x
  · obtain ⟨k,c,w⟩ := selectAt m avail (by decide) v step4
    have p := ((show [4,2,1].Nodup by decide).subperm w).perm_of_length_le (by simp [l])
    refine ⟨_,c.comp (b.comp a),Or.inr ?_⟩
    rw [← List.map_map,← List.map_map]
    exact p.symm.trans (by decide)
  · have sub : (xs.map f).map g ⊆ [1,2,3] := by
      intro x hx
      have lo := (m.range x hx).1
      have hi : ¬ 4 ≤ x := fun e => avail ⟨x,hx,e⟩
      simp; omega
    refine ⟨_,b.comp a,Or.inl ?_⟩
    rw [← List.map_map]
    exact (m.nodup.subperm sub).perm_of_length_le (by simp [l])

theorem normalizeTwo {xs : List Nat} (n : xs.Nodup) (l : xs.length = 2)
    (r : ∀ x ∈ xs, 0 < x ∧ x < 64) (h : ∀ x ∈ xs, ∀ y ∈ xs, cross x y = false) :
    ∃ f : Nat → Nat, Isometry f ∧ (xs.map f).Perm [1,2] := by
  have fam : Independent xs := ⟨n,r,h⟩
  obtain ⟨f,a,u⟩ := select fam (by omega) (by decide) (by decide) (by simp) step1
  obtain ⟨g,b,v⟩ := select (fam.map a) (by simp; omega) (by decide) (by decide) u step2
  have p := ((show [2,1].Nodup by decide).subperm v).perm_of_length_le (by simp [l])
  refine ⟨_,b.comp a,?_⟩
  rw [← List.map_map]
  exact p.symm.trans (by decide)

#print axioms normalizeTwo
#print axioms normalize
#print axioms normalizeFive
#print axioms normalizeFour
#print axioms normalizeThree
end Klein.Witt
