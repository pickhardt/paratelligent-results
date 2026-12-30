import ReplayTree
import ReplayMath
import ReplayCell
/-! Verification of sparse dual cuts shared by several omitted-pair charts.
Even row codes 2*i denote upper rows. Odd codes 2*i+1 denote lower rows.
A cut is usable for a chart only if all its upper rows are retained. -/

namespace Klein.Play
open Klein.Box hiding Region
open Klein.Fix Finset
set_option maxHeartbeats 2400000

def RB.Holds (r : RB) (w : Box.Row) : Prop := Tracks r.a w.a ∧ r.b.Has w.b

private noncomputable def weight (ws : Weights) (j : ℕ) : ℝ := ((rowAt ws j).2 : ℝ)

private theorem weight_has (ws : Weights) (j : ℕ) :
    (B.ofInt (rowAt ws j).2).Has (weight ws j) := by
  simpa only [weight, Int.cast_natCast] using B.ofInt_has ((rowAt ws j).2 : ℤ)

private theorem bound_has {r : V} {get : ℕ → RB} {ws : Weights}
    {b : Cell} {row : ℕ → Box.Row} (hr : Tracks r b.radius)
    (hg : ∀ j ∈ range ws.length, (get (rowAt ws j).1).Holds (row j)) :
    (bound r get ws).Has ((∑ j ∈ range ws.length, weight ws j * (row j).b) +
      support (combineRows ws.length (weight ws) (fun j => (row j).a)) b.radius) := by
  simp only [bound, tab_get, weighted]
  apply B.Has.add
  · apply total_has
    exact fun j hj => (weight_has ws j).mul (hg j hj).2
  · apply support_has _ hr
    intro k
    unfold combineRows
    apply total_has
    exact fun j hj => (weight_has ws j).mul ((hg j hj).1 k)

private theorem negative_sound {z : B} {x : ℝ} (h : z.Has x) (e : negative z = true) :
    x < 0 := by
  simp only [negative, Bool.and_eq_true, decide_eq_true_eq] at e
  have hw : (z.h : ℝ) < 0 := Int.cast_lt_zero.mpr e.2
  apply lt_of_mul_lt_mul_right _ unit_pos.le
  rw [zero_mul]
  exact (h e.1).2.trans_lt hw
variable {get : ℕ → RB} {b : Cell}

private theorem row_index
    (valid : ∀ i : Fin 15, (get (2*i.val)).Holds ((Tetra.word i).upper b) ∧
      (get (2*i.val+1)).Holds ((Tetra.word i).lower b))
    (m : Fin 12) (d : (0 : Fin 12) ≠ m) (z : ℕ)
    (ok : z < 30 ∧ (z % 2 = 1 ∨ (z ≠ 0 ∧ z ≠ 2*m.val))) :
    ∃ k : (Tetra.chart 0 m d).Index, (get z).Holds ((Tetra.chart 0 m d).row b k) := by
  let i : Fin 15 := ⟨z/2, by omega⟩
  by_cases odd : z % 2 = 1
  · refine ⟨.lower i, ?_⟩
    rw [show z = 2*i.val+1 from by dsimp [i]; omega]
    exact (valid i).2
  · have hp : (Tetra.chart 0 m d).retained i := by
      change z / 2 ≠ 0 ∧ z / 2 ≠ m.val
      omega
    refine ⟨.upper i hp, ?_⟩
    rw [show z = 2*i.val from by dsimp [i]; omega]
    exact (valid i).1

theorem cuts_sound {c : Region} {b : Cell} (h : c.Fits b) (guard : c.guard = true)
    {get : ℕ → RB}
    (valid : ∀ i : Fin 15, (get (2*i.val)).Holds ((Tetra.word i).upper b) ∧
      (get (2*i.val+1)).Holds ((Tetra.word i).lower b))
    {cs : List Weights} (ok : checkCuts c.radius get cs = true)
    (m : Fin 12) (hm : m.val ∈ Tetra.representatives) (d : (0 : Fin 12) ≠ m) :
    (Tetra.chart 0 m d).Tree binary b := by
  unfold checkCuts at ok
  obtain ⟨bounds, cover⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨ws, hw, hlegal⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover m.val hm)
  have neg := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp bounds ws hw)).2
  have pick (j : ℕ) : ∃ k : (Tetra.chart 0 m d).Index, j ∈ range ws.length →
      (get (rowAt ws j).1).Holds ((Tetra.chart 0 m d).row b k) := by
    by_cases hj : j < ws.length
    · have hp := of_decide_eq_true (List.all_eq_true.mp hlegal _ (List.getElem_mem hj))
      obtain ⟨k, hk⟩ := row_index valid m d ws[j].1 hp
      exact ⟨k, fun _ => by simpa only [rowAt, List.getElem?_eq_getElem hj, Option.getD_some] using hk⟩
    · exact ⟨.lower 0, fun hj' => (hj (mem_range.mp hj')).elim⟩
  choose idx hidx using pick
  exact .reject b ⟨ws.length, idx, weight ws, fun j _ => by unfold weight; positivity,
    negative_sound (bound_has (row := fun j => (Tetra.chart 0 m d).row b (idx j))
      h.radius hidx) neg⟩ (h.guard guard)
end Klein.Play
