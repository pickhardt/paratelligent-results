import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Nodup

/-! A cubical proof of the discrete Poincaré–Miranda lemma.
Each axis carries a binary coloring fixed to 0 and 1 on the opposite
walls. A small cube with a color change in every component is located
by summing a discrete coboundary with integer coefficients. -/
namespace Klein.Cubical
open Finset
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {ι : Type} [DecidableEq ι]

abbrev Grid (ι : Type) := ι → ℕ
abbrev Form (ι : Type) := List ι → Grid ι → ℤ

def move (i : ι) (t : ℕ) (x : Grid ι) : Grid ι := fun j => x j + if i = j then t else 0

@[simp] theorem move_self (i : ι) (t : ℕ) (x : Grid ι) : move i t x i = x i + t := by
  simp [move]

theorem move_other {i j : ι} (h : i ≠ j) (t : ℕ) (x : Grid ι) : move i t x j = x j := by
  simp [move,h]

@[simp] theorem move_zero (i : ι) (x : Grid ι) : move i 0 x = x := by
  funext j
  simp [move]

theorem move_comm (i j : ι) (t u : ℕ) (x : Grid ι) :
    move i t (move j u x) = move j u (move i t x) := by
  funext k
  unfold move
  exact add_right_comm _ _ _

theorem move_succ (i : ι) (t : ℕ) (x : Grid ι) :
    move i 1 (move i t x) = move i (t+1) x := by
  funext j
  by_cases h : i = j <;> simp [move,h,add_assoc]

/-- Evaluate on the oriented boundary of the list of directions. -/
def bd : List ι → Form ι → Grid ι → ℤ
  | [],_,_ => 0
  | i::l,g,x => g l (move i 1 x) - g l x - bd l (fun k => g (i::k)) x

def d (g : Form ι) : Form ι := fun l => bd l g

private theorem bd_sub (l : List ι) (f g : Form ι) (x : Grid ι) :
    bd l (fun k y => f k y - g k y) x = bd l f x - bd l g x := by
  induction l generalizing f g with
  | nil => simp [bd]
  | cons i l ih =>
    simp only [bd]
    rw [ih (fun k => f (i::k)) (fun k => g (i::k))]
    ring

private theorem bd_move (l : List ι) (i : ι) (f : Form ι) (x : Grid ι) :
    bd l (fun k y => f k (move i 1 y)) x = bd l f (move i 1 x) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [bd]
    rw [move_comm i j,ih (fun k => f (j::k))]

theorem bd_twice (l : List ι) (f : Form ι) (x : Grid ι) : bd l (d f) x = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    change bd l f (move i 1 x) - bd l f x -
      bd l (fun k y => f k (move i 1 y) - f k y - d (fun s => f (i::s)) k y) x = 0
    rw [bd_sub _ _ (d (fun s => f (i::s))),ih,sub_zero,bd_sub _ _ f,bd_move,sub_self]

def Cell (l : List ι) (x y : Grid ι) : Prop :=
  ∀ j, y j = x j ∨ j ∈ l ∧ y j = x j + 1

omit [DecidableEq ι] in
theorem Cell.base {l : List ι} {i : ι} {x y : Grid ι} (h : Cell l x y) : Cell (i::l) x y := by
  intro j
  exact (h j).imp_right (fun k => ⟨List.mem_cons_of_mem i k.1,k.2⟩)

theorem Cell.top {l : List ι} {i : ι} {x y : Grid ι}
    (hi : i ∉ l) (h : Cell l (move i 1 x) y) : Cell (i::l) x y := by
  intro j
  by_cases ij : i = j
  · subst j
    right
    exact ⟨by simp,((h i).resolve_right (fun k => hi k.1)).trans (move_self ..)⟩
  · have hj := h j
    rw [move_other ij] at hj
    exact hj.imp_right (fun k => ⟨List.mem_cons_of_mem i k.1,k.2⟩)

theorem bd_local {l : List ι} (hl : l.Nodup) (f g : Form ι) (x : Grid ι)
    (h : ∀ y, Cell l x y → ∀ k, f k y = g k y) :
    bd l f x = bd l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    simp only [bd]
    rw [h _ (Cell.top hi (fun _ => Or.inl rfl)) l,h _ (fun _ => Or.inl rfl) l,
      ih hn (fun k => f (i::k)) (fun k => g (i::k)) (fun y hy k => h y hy.base _)]

theorem bd_mul (l : List ι) (g : Form ι) (x : Grid ι) (a : ℤ) :
    bd l (fun k y => a * g k y) x = a * bd l g x := by
  induction l generalizing g with
  | nil => simp [bd]
  | cons i l ih =>
    simp only [bd]
    rw [ih (fun k => g (i::k))]
    ring


theorem bd_zero {l : List ι} (hl : l.Nodup) (g : Form ι) (x : Grid ι)
    (h : ∀ k : List ι, k.Nodup → (∀ j ∈ k, j ∈ l) →
      ∀ y, Cell l x y → (∀ j ∈ k, y j = x j) → g k y = 0) :
    bd l g x = 0 := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have sub : ∀ j ∈ l, j ∈ i::l := fun _ hj => List.mem_cons_of_mem i hj
    have top : g l (move i 1 x) = 0 :=
      h l hn sub _ (Cell.top hi (fun _ => Or.inl rfl))
        (fun j hj => move_other (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj)) _ _)
    have bot := h l hn sub x (fun _ => Or.inl rfl) (fun _ _ => rfl)
    have more : bd l (fun k => g (i::k)) x = 0 := by
      apply ih hn
      intro k hk ks y hy he
      apply h (i::k) (List.nodup_cons.mpr ⟨fun e => hi (ks _ e),hk⟩) _ y hy.base
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (hy j).resolve_right (fun r => hi r.1)
        · exact he j hj
      · intro j hj
        exact List.mem_cons.mpr ((List.mem_cons.mp hj).imp_right (ks j))
    rw [bd,top,bot,more,sub_zero,sub_zero]

def test (f : ι → Grid ι → ℤ) : List ι → Form ι
  | [] => fun _ _ => 1
  | j::s => d (fun l x => f j x * test f s l x)

theorem flat (f : ι → Grid ι → ℤ) {s : List ι} {i : ι}
    (hi : i ∈ s) {l : List ι} (hl : l.Nodup) (x : Grid ι) (a : ℤ)
    (h : ∀ y, Cell l x y → f i y = a) : test f s l x = 0 := by
  induction s generalizing l x with
  | nil => simp at hi
  | cons j s ih =>
    rcases List.mem_cons.mp hi with rfl|hs
    · rw [test,d,bd_local hl _ (fun k y => a * test f s k y) _ (by
        intro y hy k; rw [h y hy]),bd_mul]
      cases s with
      | nil =>
        -- The constant zero-form has zero coboundary.
        have q (b : List ι) : bd b (fun _ _ => 1) x = 0 := by
          clear hl
          induction b <;> simp_all only [bd,sub_self]
        rw [test,q,mul_zero]
      | cons j t => rw [test,bd_twice,mul_zero]
    · rw [test,d]
      apply bd_zero hl
      intro k hk ks y hy he
      have r : test f s k y = 0 := by
        apply ih hs hk
        intro z hz
        apply h
        intro m
        rcases hz m with hm | ⟨hm,hm'⟩
        · rw [hm]; exact hy m
        · exact Or.inr ⟨ks m hm,hm'.trans (congrArg (· + 1) (he m hm))⟩
      rw [r,mul_zero]
end Klein.Cubical

