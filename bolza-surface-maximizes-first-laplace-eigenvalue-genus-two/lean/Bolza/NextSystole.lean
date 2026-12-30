import NextRelated
import NextGenerators
import NextUndo
import NextTraceGap
import NextDisplace
import NextInfimum

/-! # Systole from the ordinary octagon presentation

Represent identifications by products of arithmetic matrices. Keeping
both directions during induction avoids any assumption that a chain
is already an oriented or reduced word. The paired embedding bounds
the trace of its representative. Only a scalar matrix can escape the
trace gap, and such a matrix cannot identify two distinct points. -/
namespace Bolza.Quasi.Mirrors.Oct
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

theorem related_move (j : Fin 8) {z : ℂ} (hz : ‖z‖ < 1) : Related z (move j z) := by
  obtain ⟨b,b',h,e⟩ := generator j
  exact ⟨hz,move_small j hz,_,b,_,b',h,e z⟩

theorem chain {z w : ℂ} (a : Relation.EqvGen Step z w) :
    z = w ∨ (Related z w ∧ Related w z) := by
  induction a with
  | rel u v t =>
    obtain ⟨j,hv,rfl⟩ := t
    have b := related_move (j+4) (move_small j hv)
    rw [move_undo j hv] at b
    exact .inr ⟨b,related_move j hv⟩
  | refl => exact .inl rfl
  | symm _ _ _ ih =>
    rcases ih with e|⟨a,b⟩
    · exact .inl e.symm
    · exact .inr ⟨b,a⟩
  | trans _ _ _ _ _ i j =>
    rcases i with rfl|⟨a,b⟩
    · exact j
    rcases j with rfl|⟨c,d⟩
    · exact .inr ⟨a,b⟩
    exact .inr ⟨a.trans c,d.trans b⟩

theorem Related.lower {z w : ℂ} (h : Related z w) (ne : z ≠ w) :
    2*(1+root)^2-1 ≤ PeriodDisk.coshDist z w := by
  obtain ⟨hz,hw,a,b,a',b',k,rfl⟩ := h
  rcases trace_gap k with ⟨rfl,rfl|rfl⟩ | ht
  · simp [eval] at ne
  · simp [eval] at ne
  have sq := pow_le_pow_left₀ (show 0 ≤ 1+root by unfold root; positivity) ht 2
  rw [sq_abs] at sq
  linarith only [sq, displacement k.det hz hw]

variable {X : Type}
theorem Octagon.lower {f : ℂ → X} (h : Octagon f)
    (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (ne : z ≠ w) (eq : f z = f w) :
    2*(1+root)^2-1 ≤ PeriodDisk.coshDist z w :=
  ((chain ((h z w hz hw).mp eq)).resolve_left ne).1.lower ne

theorem Octagon.lengths [TopologicalSpace X] {p : X → ℂ → X} {o : X}
    (h : Octagon (p o)) (centered : Tube.Centered p) : PeriodDisk.BolzaSystole p :=
  systole centered h h.lower

#print axioms chain
#print axioms Related.lower
#print axioms Octagon.lower
#print axioms Octagon.lengths
end Bolza.Quasi.Mirrors.Oct
