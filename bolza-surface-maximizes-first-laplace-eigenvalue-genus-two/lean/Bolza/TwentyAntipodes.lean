import TwentyCover

/-! # The half-turn at every point in the orbit of the center

The half-turn commutes with each generator, so its fixed set contains
the whole orbit of the center. In an embedded disk the opposite lifts of
such a point coincide, forcing the coordinate to be zero. -/

namespace Bolza.Quasi.Mirrors.Frame
open MeasureTheory PeriodDisk Metric
noncomputable section
set_option maxHeartbeats 1500000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p)
include h centered

theorem antipodes (y : X) (hy : y ∈ f.closed o) (z : ℂ) (hz : ‖z‖ < 1)
    (e : p o z = y) : p o (-z) = p o z := by
  let J (x : X) := f.g 1 (f.g 1 (f.g 1 (f.g 1 x)))
  have comm (i : Letter) (x : X) : J (f.g i x) = f.g i (J x) := by
    fin_cases i
    · obtain ⟨w,hw,rfl⟩ := onto_center centered o x
      have n : ‖-w‖ < 1 := by rwa [norm_neg]
      change J (f.g 0 (p o w)) = f.g 0 (J (p o w))
      unfold J
      rw [h.flip _ hw,h.half (star_inside hw),h.half hw,h.flip _ n,star_neg]
    · rfl
    · exact (h.central x).symm
  have fix (w : Word) : J (f.act w o) = f.act w o := by
    induction w with
    | nil =>
      have a := h.half (z:=0) (by norm_num)
      rw [neg_zero,centered.center] at a
      exact a
    | cons i w ih => rw [act,comm,ih]
  rw [← h.half hz,e]
  obtain ⟨k,rfl⟩ := hy
  exact fix (Flag.word k)

theorem small_center (sys : BolzaSystole p) {z : ℂ} (hz : ‖z‖^2 ≤ 0.41)
    (hy : p o z ∈ f.closed o) : z = 0 := by
  have b : ‖z‖ ≤ radius := Real.le_sqrt_of_sq_le hz
  have a : z ∈ patch := by rwa [patch,mem_closedBall,dist_zero_right]
  have n : -z ∈ patch := by rwa [patch,mem_closedBall,dist_zero_right,norm_neg]
  exact CharZero.neg_eq_self_iff.mp (sys.embedded o n a
    (antipodes h centered _ hy z (b.trans_lt radius_small) rfl))

#print axioms antipodes
#print axioms small_center
end
end Bolza.Quasi.Mirrors.Frame
