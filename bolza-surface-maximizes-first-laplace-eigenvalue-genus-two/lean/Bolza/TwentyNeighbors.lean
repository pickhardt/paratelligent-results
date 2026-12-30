import TwentyAntipodes
import TwentyNear
import TwentyFold

/-! # Lifts of the center orbit in the disk of radius 0.76

Fold each nonzero lift into the fundamental sector. Reflection across the
circular side then places it in the embedded disk, where the half-turn
forces every lift of a center to be zero. -/

namespace Bolza.Quasi.Mirrors.Frame
open MeasureTheory PeriodDisk
noncomputable section

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p)
include h centered

theorem neighbors (sys : BolzaSystole p) {z : ℂ} (hz : ‖z‖ ≤ 0.76)
    (hy : p o z ∈ f.closed o) :
    z = 0 ∨ ∃ i : Fin 8, z = spin^[i.val] (Triangle.a : ℂ) := by
  by_cases q : ‖z‖^2 ≤ 0.41
  · exact Or.inl (small_center h centered sys q hy)
  have nz : z ≠ 0 := by
    intro e
    norm_num [e] at q
  have m : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  obtain ⟨k,x,y,ang⟩ := fold z nz
  have n := norm_diskSpin k z
  have d : ‖diskSpin k z‖ < 1 := n.trans_lt m
  have a := h.relations (onto_center centered o)
  have w : p o (diskSpin k z) ∈ f.closed o := by
    rw [← tail_diskSpin h k m]
    obtain ⟨j,hj⟩ := hy
    rw [← hj,← act_append]
    exact ⟨_,(reduce a _ _).symm⟩
  have v : p o (circle (diskSpin k z)) ∈ f.closed o := by
    rw [← h.cross _ d]
    exact stable a w 2
  have lo : 0.41 ≤ ‖diskSpin k z‖^2 := by rw [n]; exact (lt_of_not_ge q).le
  have t := small_center h centered sys (near_circle lo (n.trans_le hz) x y ang) v
  right
  apply unfold_a k
  rw [← circle_involution d,t,circle_zero]

#print axioms neighbors
end
end Bolza.Quasi.Mirrors.Frame
