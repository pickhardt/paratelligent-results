import TwentyHead
import TwentyWindow

/-! # A partial inverse with a zero-weight value outside the disk

The inverse is chosen on the larger embedded disk. The compact support
of the cutoff lies strictly inside it. Consequently the discontinuity of
the extension at the outside edge cannot affect the weighted functions. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Mirrors Lens Metric Filter Topology Set
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000

namespace Window
variable {X : Type} (P : ℂ → X)
open Classical in
def coord (y : X) : ℂ :=
  if h : ∃ z ∈ PeriodDisk.patch, P z = y then h.choose else 1

theorem recover (inj : InjOn P PeriodDisk.patch) {z : ℂ} (hz : ‖z‖^2 ≤ 0.41) :
    coord P (P z) = z := by
  have m : z ∈ PeriodDisk.patch := by
    rw [PeriodDisk.patch,mem_closedBall,dist_zero_right]
    nlinarith [PeriodDisk.radius_pos,PeriodDisk.radius_sq]
  have h : ∃ w ∈ PeriodDisk.patch, P w = P z := ⟨z,m,rfl⟩
  rw [coord,dif_pos h]
  exact inj h.choose_spec.1 m h.choose_spec.2

def innerDisk := closedBall (0:ℂ) (Real.sqrt 0.23)

theorem mem_inner {z : ℂ} : z ∈ innerDisk ↔ ‖z‖^2 ≤ 0.23 := by
  rw [innerDisk,mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (by norm_num)]

theorem inactive {y : X} (h : y ∉ P '' innerDisk) :
    capped (‖coord P y‖^2) = 0 := by
  apply cap_high
  unfold coord
  split
  next e =>
    by_contra! lt
    exact h ⟨e.choose,mem_inner.mpr lt.le,e.choose_spec.2⟩
  next => norm_num

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X}

theorem outside (cont : ContinuousOn P (ball (0:ℂ) 1))
    (centered : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x))
    {y : X} (h : y ∉ P '' innerDisk) :
    ∀ᶠ w in 𝓝 (0:ℂ), capped (‖coord P (Tube.scaled p y w)‖^2) = 0 := by
  have sub : innerDisk ⊆ ball (0:ℂ) 1 := by
    apply closedBall_subset_ball
    exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by norm_num)
  have cl : IsClosed (P '' innerDisk) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (cont.mono sub)).isClosed
  have d : ContinuousAt (fun w : ℂ => w / 2) 0 := by fun_prop
  have e : ContinuousAt (Tube.scaled p y) 0 :=
    ((charts y).cont.continuousAt (isOpen_ball.mem_nhds (by simp))).comp d
  have k : Tube.scaled p y 0 ∈ (P '' innerDisk)ᶜ := by
    simpa [Tube.scaled,centered.center] using h
  have r : ∀ᶠ w in 𝓝 (0:ℂ), Tube.scaled p y w ∉ P '' innerDisk := e (cl.isOpen_compl.mem_nhds k)
  exact r.mono (fun _ a => inactive P a)
#print axioms recover
#print axioms outside
end Window
end
end Bolza.Quasi.Surface
