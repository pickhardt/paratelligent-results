import FTCube
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The sum over a cubical box has only boundary contributions.
The distinguished upper wall reproduces the lower-dimensional count. -/
namespace Klein.Cubical
open Finset
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {ι : Type} [DecidableEq ι]

def scan (n : ℕ) : List ι → (Grid ι → ℤ) → Grid ι → ℤ
  | [],g,x => g x
  | i::l,g,x => ∑ t ∈ range n, scan n l g (move i t x)

theorem scan_sub (n : ℕ) (l : List ι) (g h : Grid ι → ℤ) (x : Grid ι) :
    scan n l (fun y => g y - h y) x = scan n l g x - scan n l h x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [scan,ih,Finset.sum_sub_distrib]

theorem scan_move (n : ℕ) (l : List ι) (g : Grid ι → ℤ) (x : Grid ι) (i : ι) :
    scan n l (fun y => g (move i 1 y)) x = scan n l g (move i 1 x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [scan,ih]
    exact sum_congr rfl (fun t _ => congrArg (scan n l g) (move_comm ..))

theorem scan_delta (n : ℕ) (l : List ι) (g : Grid ι → ℤ) (x : Grid ι) (i : ι) :
    scan n (i::l) (fun y => g (move i 1 y) - g y) x =
      scan n l g (move i n x) - scan n l g x := by
  simp only [scan,scan_sub,scan_move,move_succ]
  simpa only [move_zero] using
    Finset.sum_range_sub (fun t => scan n l g (move i t x)) n

theorem scan_wall (n : ℕ) (l : List ι) {i : ι} (hi : i ∉ l)
    (g h : Grid ι → ℤ) (x : Grid ι) (e : ∀ y : Grid ι, y i = x i → g y = h y) :
    scan n l g x = scan n l h x := by
  induction l generalizing x with
  | nil => exact e _ rfl
  | cons j l ih =>
    rw [scan,scan]
    obtain ⟨ij,t⟩ : i ≠ j ∧ i ∉ l := by simpa using hi
    apply sum_congr rfl
    intro u _
    apply ih t
    intro y ey
    exact e y (ey.trans (move_other (Ne.symm ij) _ _))

@[simp] theorem scan_zero (n : ℕ) (l : List ι) (x : Grid ι) :
    scan n l (fun _ => 0) x = 0 := by
  induction l generalizing x <;> simp_all only [scan,Finset.sum_const_zero]

theorem scan_bd (n : ℕ) (l : List ι) (i : ι) (g : Form ι) (x : Grid ι) :
    scan n (i::l) (bd (i::l) g) x =
      scan n l (g l) (move i n x) - scan n l (g l) x -
      ∑ t ∈ range n, scan n l (bd l (fun k => g (i::k))) (move i t x) := by
  rw [show bd (i::l) g = (fun y => g l (move i 1 y) - g l y -
    bd l (fun k => g (i::k)) y) from rfl,scan_sub,scan_delta,scan]

theorem scan_vanish (n : ℕ) (l : List ι) (hn : l.Nodup) (g : Form ι) (x : Grid ι)
    (hx : ∀ j ∈ l, x j = 0)
    (hg : ∀ j ∈ l, ∀ k : List ι, k.Nodup → (∀ r ∈ k, r ∈ l) → j ∉ k →
      ∀ y : Grid ι, y j = 0 ∨ y j = n → g k y = 0) :
    scan n l (bd l g) x = 0 := by
  induction l generalizing g x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hnot⟩ := List.nodup_cons.mp hn
    have a := hx i (by simp)
    have b := hg i (by simp) l hnot (fun _ hr => List.mem_cons_of_mem _ hr) hi
    have top := scan_wall n l hi (g l) (fun _ => 0) (move i n x)
      (fun y hy => b y (.inr (by simpa [a] using hy)))
    have bot := scan_wall n l hi (g l) (fun _ => 0) x (fun y hy => b y (.inl (hy.trans a)))
    have side (t : ℕ) : scan n l (bd l (fun k => g (i::k))) (move i t x) = 0 := by
      apply ih hnot
      · intro j hj
        rw [move_other (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj))]
        exact hx j (List.mem_cons_of_mem _ hj)
      intro j hj k hk ks hjk y hy
      exact hg j (List.mem_cons_of_mem _ hj) (i::k)
        (List.nodup_cons.mpr ⟨fun h => hi (ks _ h),hk⟩)
        (fun r hr => List.mem_cons.mpr ((List.mem_cons.mp hr).imp_right (ks r)))
        (by simp [hjk,show j ≠ i from fun e => hi (e ▸ hj)]) _ hy
    simp only [scan_bd,top,bot,side,scan_zero,Finset.sum_const_zero,sub_zero]

def Walls (n : ℕ) (f : ι → Grid ι → ℤ) :=
  ∀ i x, (x i = 0 → f i x = 0) ∧ (x i = n → f i x = 1)

theorem count_one (n : ℕ) (f : ι → Grid ι → ℤ) (h : Walls n f) (l : List ι)
    (hn : l.Nodup) (x : Grid ι) (hx : ∀ j ∈ l, x j = 0) :
    scan n l (test f l l) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hnot⟩ := List.nodup_cons.mp hn
    have a := hx i (by simp)
    let g : Form ι := fun k y => f i y * test f l k y
    have top := scan_wall n l hi (g l) (test f l l) (move i n x)
      (fun y hy => by unfold g;rw [(h _ y).2 (by simpa [a] using hy),one_mul])
    have bot := scan_wall n l hi (g l) (fun _ => 0) x
      (fun y hy => by unfold g;rw [(h _ y).1 (hy.trans a),zero_mul])
    have offset (t : ℕ) : ∀ j ∈ l, move i t x j = 0 := by
      intro j hj
      rw [move_other (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj))]
      exact hx j (List.mem_cons_of_mem _ hj)
    have side (t : ℕ) : scan n l (bd l (fun k => g (i::k))) (move i t x) = 0 := by
      apply scan_vanish n l hnot _ _ (offset _)
      intro j hj k hk ks hjk y hy
      have hn' := List.nodup_cons.mpr (show i ∉ k ∧ k.Nodup from ⟨fun u => hi (ks _ u),hk⟩)
      have u : j ∉ i::k := by simp [hjk,show j ≠ i from fun e => hi (e ▸ hj)]
      have b : test f l (i::k) y = 0 := by
        apply flat f hj hn' y (f j y)
        intro z hz
        have eq := (hz j).resolve_right (fun t => u t.1)
        rcases hy with lo | high
        · rw [(h _ _).1 (eq.trans lo),(h _ y).1 lo]
        · rw [(h _ _).2 (eq.trans high),(h _ y).2 high]
      exact (congrArg (f i y * ·) b).trans (mul_zero _)
    change scan n (i::l) (bd (i::l) g) x = 1
    rw [scan_bd,top,bot,ih hnot _ (offset n)]
    simp only [side,scan_zero,Finset.sum_const_zero,sub_zero]

theorem witness (n : ℕ) (l : List ι) (hn : l.Nodup) (g : Grid ι → ℤ) (x : Grid ι)
    (hx : ∀ j ∈ l, x j = 0) (ne : scan n l g x ≠ 0) :
    ∃ y : Grid ι, g y ≠ 0 ∧ (∀ j ∈ l, y j < n) ∧ ∀ j ∉ l, y j = x j := by
  induction l generalizing x with
  | nil => exact ⟨x,ne,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hnot⟩ := List.nodup_cons.mp hn
    rw [scan] at ne
    obtain ⟨t,ht,e⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨y,hy,lo,same⟩ := ih hnot (move i t x) (by
      intro j hj
      rw [move_other (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj))]
      exact hx j (List.mem_cons_of_mem _ hj)) e
    refine ⟨y,hy,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with h|h
      · subst j
        simpa [same i hi,hx i (by simp)] using (show y i < n by
          rw [same i hi,move_self,hx i (by simp),zero_add]; exact mem_range.mp ht)
      · exact lo j h
    · intro j hj
      obtain ⟨a,b⟩ : j ≠ i ∧ j ∉ l := by simpa using hj
      exact (same _ b).trans (move_other (Ne.symm a) _ _)

theorem discrete [Fintype ι] (n : ℕ) (f : ι → Grid ι → ℤ) (h : Walls n f) :
    ∃ x : Grid ι, (∀ j, x j < n) ∧ ∀ j, ∃ y : Grid ι,
      (∀ i, y i = x i ∨ y i = x i + 1) ∧ f j y ≠ f j x := by
  let l := (Finset.univ : Finset ι).toList
  have m (j : ι) : j ∈ l := by simp [l]
  have nd : l.Nodup := Finset.nodup_toList _
  have zero : ∀ j ∈ l, (0 : Grid ι) j = 0 := fun _ _ => rfl
  obtain ⟨x,hx,b,_⟩ := witness n l nd (test f l l) 0 zero (by rw [count_one n f h l nd 0 zero]; decide)
  refine ⟨x,fun j => b j (m j),fun j => ?_⟩
  by_contra! bad
  exact hx (flat f (m j) nd x (f j x) (fun y hy =>
    bad y (fun i => (hy i).imp_right (fun t => t.2))))

#print axioms discrete
end Klein.Cubical
