import Fix
import BoxState
/-! The executable coordinates of a subdivision cell, with their relation
to the original real-valued cell and its midpoint split. -/

namespace Klein.Play
open Klein.Box hiding Region
open Klein.Fix

def Tracks (v : V) (p : Point) : Prop := ∀ i, (v i).Has (p i)

theorem cache_eq (f : V) : cache f = f := by
  funext i
  simp [cache, entries]

namespace Region

def Fits (c : Region) (b : Cell) : Prop := Tracks c.lo b.lo ∧ Tracks c.hi b.hi
variable {c : Region} {b : Cell}

theorem Fits.center (h : c.Fits b) : Tracks c.center b.center := by
  rw [Region.center, cache_eq]
  exact fun i => ((h.1 i).add (h.2 i)).half

theorem Fits.radius (h : c.Fits b) : Tracks c.radius b.radius := by
  rw [Region.radius, cache_eq]
  exact fun i => ((h.2 i).sub (h.1 i)).half

private theorem tracks_update {v : V} {p : Point} (h : Tracks v p) (i : Fin 12)
    {a : B} {x : ℝ} (ha : a.Has x) :
    Tracks (cache (write v i a)) (Function.update p i x) := by
  rw [cache_eq]
  intro j
  unfold write
  by_cases e : j = i
  · subst j; simp only [if_true, Function.update_self]; exact ha
  · simp only [e, if_false, Function.update_of_ne e]; exact h j

theorem Fits.split (h : c.Fits b) (i : Fin 12) :
    ∃ t, (c.left i).Fits (b.left i t) ∧ (c.right i).Fits (b.right i t) := by
  have hm : (c.midpoint i).Has (b.center i) := ((h.1 i).add (h.2 i)).half
  have lo : Tracks (cache c.lo) b.lo := by rw [cache_eq]; exact h.1
  have hi : Tracks (cache c.hi) b.hi := by rw [cache_eq]; exact h.2
  exact ⟨b.center i, ⟨lo, tracks_update h.2 i hm⟩, ⟨tracks_update h.1 i hm, hi⟩⟩

private theorem refPoint_has : Tracks refPoint binary := by
  rw [refPoint, cache_eq]
  intro i
  dsimp only [binary]
  split
  · convert B.rat_has (4*8862963027921551) 18014398509481984 using 1; norm_num
  · convert B.rat_has 8862963027921551 18014398509481984 using 1

theorem initial : start.Fits (root binary) := by
  simp only [Fits, start, root, cache_eq]
  constructor
  · intro i
    apply (refPoint_has i).sub
    split
    · convert B.rat_has 332 100000 using 1; norm_num
    · convert B.ofInt_has 6 using 1
  · intro i
    apply (refPoint_has i).add
    split
    · convert B.rat_has 128 1000 using 1; norm_num
    · convert B.ofInt_has 6 using 1

private theorem leCheck_sound {u v : B} {s t : ℝ} (hs : u.Has s) (ht : v.Has t)
    (e : leCheck u v = true) : s ≤ t := by
  simp only [leCheck, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨hu, hv⟩, e⟩ := e
  exact le_of_mul_le_mul_right
    ((hs hu).2.trans ((Int.cast_le.mpr e).trans (ht hv).1)) unit_pos

private theorem tolerance_has (i : Fin 12) : (tolerance i).Has (goalRadius i) := by
  unfold tolerance goalRadius
  split
  · convert B.rat_has 299 10000 using 1; norm_num
  · convert B.rat_has 499 10000 using 1; norm_num

theorem Fits.accept (h : c.Fits b) (e : c.accept = true) : Target binary b := by
  intro i
  have p := List.all_eq_true.mp e i (List.mem_finRange i)
  simp only [targetLo, targetHi, cache_eq, Bool.and_eq_true] at p
  exact ⟨leCheck_sound ((refPoint_has i).sub (tolerance_has i)) (h.1 i) p.1,
    leCheck_sound (h.2 i) ((refPoint_has i).add (tolerance_has i)) p.2⟩

private theorem endpoints (h : c.Fits b) (e : c.guard = true)
    (i : Fin 12) (hi : i.val < 6) : 1.96465 ≤ b.lo i ∧ 0 ≤ b.hi i := by
  have p := List.all_eq_true.mp e i (List.mem_finRange i)
  simp only [hi, if_true, Bool.and_eq_true] at p
  have hr : (B.rat 196465 100000).Has 1.96465 := by
    convert B.rat_has 196465 100000 using 1; norm_num
  exact ⟨leCheck_sound hr (h.1 i) p.1, leCheck_sound B.zero_has (h.2 i) p.2⟩

theorem Fits.guard (h : c.Fits b) (e : c.guard = true) : b.guarded :=
  fun i hi => (endpoints h e i hi).1

theorem Fits.positive (h : c.Fits b) (e : c.guard = true) : Box.Positive b.center := by
  intro i hi
  obtain ⟨hl, hu⟩ := endpoints h e i hi
  unfold Cell.center
  linarith
end Region
end Klein.Play
