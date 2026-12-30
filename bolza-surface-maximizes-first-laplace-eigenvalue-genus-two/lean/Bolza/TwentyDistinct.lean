import TwentyDistinctMetric
import TwentyDistinctAlgebra

/-! # The six representatives give distinct centers -/
namespace Bolza.Quasi.Mirrors.Frame
open MeasureTheory PeriodDisk
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p)
include h centered

theorem act_head_move (i : Letter) (j : Fin 6) :
    f.g i (f.act (Flag.head j) o) = f.act (Flag.head (Flag.move i j).1) o := by
  have f0 := h.flip 0 (by norm_num)
  have r0 := h.rot 0 (by norm_num)
  rw [star_zero,centered.center] at f0
  rw [show spin 0 = 0 by simp [spin],centered.center] at r0
  have fix : Flag.run (fun i => f.g i) (Flag.move i j).2 o = o := by
    fin_cases i <;> fin_cases j <;> simp [Flag.move,Flag.run,r0,f0]
  rw [act_run,act_run,Flag.head_step (g:=fun i => f.g i)
    (h.relations (onto_center centered o)),fix]

theorem distinct (sys : BolzaSystole p) :
    Function.Injective (fun j : Fin 6 => f.act (Flag.head j) o) := by
  apply Flag.six_injective _ (f.g 1) (f.g 2) (act_head_move h centered 1)
    (act_head_move h centered 2)
  change f.g 2 o ≠ f.g 1 (f.g 1 (f.g 2 o))
  have c := h.cross 0 (by norm_num)
  rw [centered.center,circle_zero] at c
  have ha : ‖(Triangle.a:ℂ)‖ < 1 := by
    rw [← circle_zero]
    exact circle_inside (by norm_num)
  rw [c,h.rot _ ha,h.rot _ (spin_inside ha)]
  exact opposite_separate sys o

#print axioms act_head_move
#print axioms distinct
end
end Bolza.Quasi.Mirrors.Frame
