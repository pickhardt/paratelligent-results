import TwentyLocal
import TwentyWords
import NineteenMeasure

/-! # Word maps in centered disks

Conjugation, rotation and reflection act orthogonally after recentering.
Composition therefore supplies a local action for each disk representative. -/
namespace Bolza.Quasi.Mirrors.Frame
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

theorem inj_word (f : Frame (Surface.area ν)) (w : Word) :
    Function.Injective (f.act w) :=
  (f.embedding w).injective

variable [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p)
include h centered

theorem local_word (w : Word) : LocalAction p (f.act w) := by
  have generator (i : Letter) : LocalAction p (f.g i) := by
    obtain ⟨a,b,c⟩ := h.localAction centered
    fin_cases i
    · exact a
    · exact b
    · exact c
  induction w with
  | nil => exact fun _ => ⟨LinearIsometryEquiv.refl ℝ ℂ,fun _ _ => rfl⟩
  | cons i w ih => exact (generator i).comp ih

theorem cont_word (charts : ∀ x, Disk.Chart ν (p x)) (w : Word) :
    Continuous (f.act w) :=
  (local_word h centered w).continuous centered charts

#print axioms inj_word
#print axioms local_word
#print axioms cont_word
end
end Bolza.Quasi.Mirrors.Frame
