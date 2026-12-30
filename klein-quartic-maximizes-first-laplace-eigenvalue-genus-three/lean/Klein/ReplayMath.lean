import Fix
import BoxState

namespace Klein.Play
open Klein.Box Klein.Fix Finset
set_option maxHeartbeats 2500000

@[simp] theorem tab_get {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) :
    (tab n f).get i = f i := by simp [Tab.get,tab]

theorem total_has {f : ℕ → B} {g : ℕ → ℝ} (n : ℕ)
    (a : ∀ i ∈ range n, (f i).Has (g i)) :
    (totalB f n).Has (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa [totalB] using B.zero_has
  | succ n ih =>
    rw [totalB,sum_range_succ]
    exact (ih (fun i hi => a i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))).add
      (a n (mem_range.mpr (Nat.lt_succ_self n)))

theorem sum_has {α : Type} {f : α → B} {g : α → ℝ} (l : List α)
    (a : ∀ i, (f i).Has (g i)) :
    ((l.map f).foldr (· + ·) 0).Has ((l.map g).sum) := by
  induction l with
  | nil => exact B.zero_has
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.foldr_cons,List.sum_cons]
    exact (a i).add ih

theorem prod_has {α : Type} {f : α → B} {g : α → ℝ} (l : List α)
    (a : ∀ i, (f i).Has (g i)) :
    ((l.map f).foldr (· * ·) 1).Has ((l.map g).prod) := by
  induction l with
  | nil => exact B.one_has
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.foldr_cons,List.prod_cons]
    exact (a i).mul ih

theorem support_has {v r : Fin 12 → B} {z y : Point}
    (a : ∀ i, (v i).Has (z i)) (b : ∀ i, (r i).Has (y i)) :
    (supportB v r).Has (support z y) := by
  have e : support z y = ((List.finRange 12).map fun i => |z i| * y i).sum := by
    unfold support
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rw [e]; exact sum_has _ fun i => (a i).abs.mul (b i)
open Tetra

theorem cross_has (i m j : ℕ) : (crossB i m j).Has (sign m j) := by
  unfold crossB sign; split
  · exact B.one_has
  · exact B.one_has.neg

theorem shift_has (i j : ℕ) : (shiftB i j).Has (shift i j) := by
  unfold shiftB shift
  split
  · split
    · exact B.one_has
    · exact B.one_has.neg
  · exact B.zero_has

theorem delta_has (i m j : ℕ) (k : Fin 12) :
    (deltaB i m j k).Has (displacement i m j k) := by
  unfold deltaB displacement basis
  simp only [Pi.add_apply]
  apply B.Has.add
  · split
    · exact (cross_has i m j).half
    · exact B.zero_has
  · split
    · exact (cross_has i m j).half.mul (shift_has i j)
    · exact B.zero_has

theorem pointSum {α : Type} (l : List α) (f : α → Point) (k : Fin 12) :
    (l.map f).sum k = (l.map (fun i => f i k)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
end Klein.Play
