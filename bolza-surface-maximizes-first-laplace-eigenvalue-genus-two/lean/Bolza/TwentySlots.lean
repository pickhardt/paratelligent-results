import TwentyMatch

/-! # The three disk centers associated to a flag

The two adjacent centers of the base tile are obtained by crossing its
circular side and by rotating that image back through one eighth-turn.
Appending these words transports both centers together with the tile. -/

namespace Bolza.Quasi.Mirrors.Flag
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500

def leftSlot (k : Fin 96) : Fin 6 := (split (normal (word k ++ [2]))).1
def rightSlot (k : Fin 96) : Fin 6 :=
  (split (normal (word k ++ (List.replicate 7 1 ++ [2])))).1

theorem slots (k : Fin 96) :
    (split k).1 ≠ leftSlot k ∧ (split k).1 ≠ rightSlot k ∧ leftSlot k ≠ rightSlot k := by
  revert k
  decide +kernel

#print axioms slots
end Bolza.Quasi.Mirrors.Flag

namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors
noncomputable section
set_option maxHeartbeats 1500000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

omit [T2Space X] in
theorem origin (k : Fin 96) :
    q.mirrors.act (Flag.word k) q.center = q.disk (Flag.split k).1 0 := by
  have e := tail_diskSpin (f:=q.mirrors) q.lift (Flag.split k).2 (z:=0) (by norm_num)
  rw [norm_eq_zero.mp ((norm_diskSpin _ 0).trans norm_zero),centered.center] at e
  rw [Flag.word,Flag.form,Frame.act_append,e,disk,Function.comp_apply,centered.center]

omit [T2Space X] in
private theorem word_center (k : Fin 96) (w : Word) :
    q.mirrors.act (Flag.word k) (q.mirrors.act w q.center) =
      q.disk (Flag.split (Flag.normal (Flag.word k ++ w))).1 0 := by
  have a := q.lift.relations (onto_center centered q.center)
  rw [← Frame.act_append,Frame.reduce a,q.origin]

omit [T2Space X] in
private theorem crossed :
    q.mirrors.act [2] q.center = p q.center (Triangle.a : ℂ) := by
  have e := q.lift.cross 0 (by norm_num)
  rw [centered.center,circle_zero] at e
  exact e

omit [T2Space X] in
theorem leftSlot_center (k : Fin 96) :
    q.mirrors.act (Flag.word k) (p q.center (Triangle.a : ℂ)) =
      q.disk (Flag.leftSlot k) 0 := by
  rw [← q.crossed,q.word_center]
  rfl

omit [T2Space X] in
theorem rightSlot_center (k : Fin 96) :
    q.mirrors.act (Flag.word k) (p q.center (spin^[7] (Triangle.a : ℂ))) =
      q.disk (Flag.rightSlot k) 0 := by
  have hz : ‖(Triangle.a : ℂ)‖ < 1 := by
    rw [← circle_zero]
    exact circle_inside (by norm_num)
  have e := q.word_center k (List.replicate 7 1 ++ [2])
  rw [Frame.act_append,q.crossed] at e
  have r : q.mirrors.act (List.replicate 7 1) (p q.center (Triangle.a : ℂ)) =
      p q.center (spin^[7] (Triangle.a : ℂ)) :=
    tail_diskSpin (f:=q.mirrors) q.lift 7 hz
  rw [r] at e
  exact e

#print axioms origin
#print axioms leftSlot_center
#print axioms rightSlot_center
end
end Bolza.Quasi.Surface.Layout
