import WAreaNeighbors
import WCutoffMirror
import WCenterPhase

/-! # Polynomial values in the six disk charts

The comparison polynomial is selected by the center of the small disk.
Its values are needed even where the raw representative switches chart.
The frame rule records how to evaluate the two rows after the change of
angular coordinates. The geometry supplies the common lens. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Mirrors Broad QCenter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}

def diskPoint (p : X → ℂ → X) (o : X) (f : Frame (Surface.area ν)) (i : Fin 6) (b : ℂ) :=
  f.act (Flag.head i) (p o b)

/-- A chartwise rule for evaluating the identified scalar components
in a common tangent frame, including the row index, sign, and orientation. -/
def MirrorRows (f : Frame (Surface.area ν)) (B : Fin 6 → ℂ → ℂ) : Prop :=
  ∀ (i j : Fin 6) (k l : Fin 16) (z w : ℂ), i ≠ j →
    ‖z‖^2 ≤ 0.23 → ‖w‖^2 ≤ 0.23 →
    circle (Broad.diskSpin k z) = Broad.diskSpin l w →
    (∀ x y : X, f.act (Flag.head i) x = f.act (Flag.head j) y →
      f.g 2 (f.act (Flag.tail k) x) = f.act (Flag.tail l) y) →
    ∃ (m : Fin 3) (u : ℂ) (R : ℂ ≃ₗᵢ[ℝ] ℂ),
      Mirror.Tangent (Broad.diskSpin k z) u ∧
      B i z = R (eval m.val (Broad.diskSpin k z) u) ∧
      B j w = R (acrossValue m.val (Broad.diskSpin k z) u)

variable (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (c : Tube.Centered p) (sys : PeriodDisk.BolzaSystole p)
include h c

theorem disk_stays (i : Fin 6) {b z : ℂ} (hb : ‖b‖^2 ≤ 0.17)
    (hz : z ∈ closedBall (0:ℂ) diskRadius) :
    ∃ w : ℂ, ‖w‖^2 < 0.23 ∧ diskPoint p o f i w = p (diskPoint p o f i b) z := by
  obtain ⟨T,act⟩ := Frame.local_word h c (Flag.head i) (p o b)
  have base : b ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith only [hb]
  obtain ⟨r,hr,move⟩ := c.move o b base
  have ht : T.symm z ∈ closedBall (0:ℂ) diskRadius := by
    rwa [mem_closedBall,dist_zero_right,T.symm.norm_map,← dist_zero_right,← mem_closedBall]
  refine ⟨back b r (T.symm z),inside hb hr ht,?_⟩
  have b1 : ‖T.symm z‖ < 1 := by simpa [mem_ball] using small_ball ht
  rw [diskPoint,diskPoint,← chart_back hb hr move ht,act _ b1,T.apply_symm_apply]

include sys in
theorem MirrorRows.aligned {B : Fin 6 → ℂ → ℂ} (m : MirrorRows f B)
    {i j : Fin 6} {z w : ℂ} (hz : ‖z‖^2 ≤ 0.23) (hw : ‖w‖^2 ≤ 0.23)
    (e : diskPoint p o f i z = diskPoint p o f j w) :
    Aligned (B i z) (B j w) := by
  by_cases q : i = j
  · subst j
    have small (t : ℂ) (a : ‖t‖^2 ≤ 0.23) : t ∈ PeriodDisk.patch := by
      rw [PeriodDisk.patch,mem_closedBall,dist_zero_right]
      exact Real.le_sqrt_of_sq_le (a.trans (by norm_num))
    have eq := sys.embedded o (small _ hz) (small _ hw) (Frame.inj_word f _ e)
    exact Or.inl (congrArg (B i) eq)
  have ne : f.act (Flag.head i) o ≠ f.act (Flag.head j) o :=
    fun eq => q (Frame.distinct h c sys eq)
  obtain ⟨k,l,cross,a⟩ := common_mirror h c sys (Flag.head i) (Flag.head j) z w hz hw e ne
  obtain ⟨n,u,R,t,r,s⟩ := m i j k l z w q hz hw cross a
  rw [r,s]
  exact Aligned.across n R (by rwa [Broad.norm_diskSpin])
    (by rwa [cross,Broad.norm_diskSpin]) t

#print axioms disk_stays
#print axioms MirrorRows.aligned
end
end Bolza.Quasi.Weight
