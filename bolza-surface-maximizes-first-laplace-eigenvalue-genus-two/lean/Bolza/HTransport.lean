import HMetric
import WAreaColumns
import WCutoffGeometry

/-! Pullback of an oriented disk column in a centered frame. The inverse
coordinate is holomorphic, even for a disk originally indexed with the
opposite orientation. Its square derivative cancels the metric factor. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Filter Topology Tube Poincare Poincare.Center Mirrors QCenter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] {ν : Measure X}
    {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (d : DiskColumn p o f) (c : Centered p) (sys : PeriodDisk.BolzaSystole p)

def DiskColumn.moved (d : DiskColumn p o f) (c : Centered p) (y : X)
    (i : Fin 6) (z w : ℂ) :=
  deriv (transition c y z) z ^ 2 * star (d.piece i w)

include sys in
theorem DiskColumn.transport (i : Fin 6) {u : ℂ} (hu : ‖u‖^2 ≤ 0.23) :
    let y := diskPoint p o f i u
    ∃ Z P : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ PolynomialGerm P ∧
      (∀ᶠ z in 𝓝 (0:ℂ), let w := orientDisk (d.disks.reverse i) (Z z)
        ‖w‖^2 ≤ 0.41 ∧ diskPoint p o f i w = p y z ∧ d.moved c y i z w = P z) := by
  intro y
  let e := d.disks.reverse i
  let b := orientDisk e u
  let r := d.disks.phase i
  let D := fun w => diskPoint p o f i (orientDisk e w)
  have h : Positioned p D r := d.disks.law i
  have eq : D b = y := by unfold D b; rw [orient_twice]
  have hb : ‖b‖^2 ≤ 0.23 := by unfold b; rwa [orientDisk_norm]
  obtain ⟨hr,m⟩ := h b (Active.base_ball hb)
  let Z := back b (r b)
  have z0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have an : AnalyticOnNhd ℂ Z (ball (0:ℂ) 1) := Active.back_analytic hb hr
  have loc (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : D (Z z) = p y z := by
    rw [← m _ (Active.back_ball hb hr hz),Active.shift_back hb hr hz,eq]
  refine ⟨Z,_,an 0 z0,⟨d.row i,star (d.scalar i),Z,(norm_star _).trans (d.unit i),
    an 0 z0,EventuallyEq.rfl⟩,?_⟩
  have sm : ∀ᶠ z in 𝓝 (0:ℂ), ‖Z z‖^2 < 0.41 :=
    ((an 0 z0).continuousAt.norm.pow 2) (gt_mem_nhds (by
      change ‖back b (r b) 0‖^2 < 0.41
      rw [back_zero]; linarith only [hb]))
  filter_upwards [sm,isOpen_ball.mem_nhds z0] with z hsmall hz
  refine ⟨by rw [orientDisk_norm]; exact hsmall.le,loc z hz,?_⟩
  have hw : Z z ∈ ball (0:ℂ) 1 := Active.back_ball hb hr hz
  have cmp := Active.compare c sys y (r:=r (Z z)) hz hw (an z hz).differentiableAt (by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw'
    rw [← loc z hz,← loc w hw']
    exact (h _ hw).2 _ (Active.back_ball hb hr hw'))
  simp only [DiskColumn.moved,DiskColumn.piece,orient_twice,cmp]
  exact cancel_metric hw (h _ hw).1 _ _ _
end
end Bolza.Quasi.Weight
