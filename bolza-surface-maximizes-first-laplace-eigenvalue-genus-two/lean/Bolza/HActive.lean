import Mathlib.Analysis.InnerProductSpace.Calculus
import HSum
import HTransport
import HBlend
import TwentyPair

/-! An active disk contributes a polynomial germ times a smooth cutoff.
A disk outside its closed support contributes zero near the point. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial Weight Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (d : DiskColumn p q.center q.mirrors)

def factor (y : X) (i : Fin 6) (z : ℂ) : ℂ := q.term i (p y z)

def component (y : X) (i : Fin 6) (z : ℂ) :=
  d.moved centered y i z (q.point i (p y z))

omit [T2Space X] in
theorem component_zero (i : Fin 6) {u : ℂ} (hu : ‖u‖^2 ≤ 0.23) :
    q.component d (q.disk i u) i 0 = star (d.piece i u) := by
  rw [component,DiskColumn.moved,QCenter.Active.at_zero centered q.lengths,centered.center,
    point,Window.recover _ (q.disk_inj i) (by linarith only [hu] : ‖u‖^2 ≤ 0.41),
    one_pow,one_mul]

omit [T2Space X] in
theorem active_piece (y : X) (i : Fin 6) (h : y ∈ q.disk i '' Window.innerDisk) :
    PolynomialGerm (q.component d y i) ∧ ContDiffAt ℝ 1 (q.factor y i) 0 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨Z,P,a,g,f⟩ := d.transport centered q.lengths i (Window.mem_inner.mp hu)
  have e : (q.component d (q.disk i u) i =ᶠ[𝓝 0] P) ∧
      q.factor (q.disk i u) i =ᶠ[𝓝 0] fun z => (capped (‖Z z‖^2) : ℂ) := by
    apply Filter.eventually_and.mp
    filter_upwards [f] with z hz
    let w := orientDisk (d.disks.reverse i) (Z z)
    have eq : q.disk i w = p (q.disk i u) z := hz.2.1
    have recov : q.point i (p (q.disk i u) z) = w := by
      rw [← eq,point,Window.recover _ (q.disk_inj i) hz.1]
    rw [component,factor,term,recov]
    exact ⟨hz.2.2,by rw [show ‖w‖ = ‖Z z‖ from orientDisk_norm _ _]⟩
  obtain ⟨j,v,W,n,a',eq⟩ := g
  refine ⟨⟨j,v,W,n,a',e.1.trans eq⟩,?_⟩
  have b : ContDiffAt ℝ 1 Z 0 := a.contDiffAt.restrict_scalars ℝ
  have t : ContDiffAt ℝ 1 (fun z => capped (‖Z z‖^2)) 0 :=
    (capped_smooth.of_le (by norm_num)).contDiffAt.comp 0 (b.norm_sq ℝ)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 t).congr_of_eventuallyEq e.2

theorem factor_off (y : X) (i : Fin 6) (h : y ∉ q.disk i '' Window.innerDisk) :
    q.factor y i =ᶠ[𝓝 0] fun _ => 0 := by
  have cont : ContinuousOn (q.disk i) (Metric.ball (0:ℂ) 1) :=
    (Frame.cont_word (f:=q.mirrors) q.lift centered charts (Flag.head i)).comp_continuousOn
      (charts q.center).cont
  filter_upwards [twice (Window.outside _ cont centered charts h)] with z hz
  rw [Tube.scaled,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at hz
  simp only [factor,term,point,hz,Complex.ofReal_zero]

end
end Bolza.Quasi.Surface.Layout
