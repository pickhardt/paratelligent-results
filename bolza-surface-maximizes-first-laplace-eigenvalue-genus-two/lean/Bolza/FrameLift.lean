import RealQuadraticDisk
import FrameCharts
import FrameLocal
import FrameNorm

/-! A centered holomorphic disk cover admits local analytic lifting.
Use the disk coefficient formula to recover smoothness of the metric
in the two chart coframes. Only the norm of the disk phase is used. -/
namespace Bolza.Geo.MonicDisks
open PeriodSym.Curve ChartFrame Filter Topology Metric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {ρ : Point → ℝ}

def Lifts (v : MonicDisks ρ) : Prop :=
  ∀ g : CurveGerm, ∃ z : ℂ → ℂ, AnalyticAt ℂ z g.t ∧ z g.t = 0 ∧
    ∀ᶠ t in 𝓝 g.t, v.cover (g.point g.t) (z t) = g.point t

theorem Lifts.metric {v : MonicDisks ρ} (l : v.Lifts) (d : Density ρ) :
    FrameMetric ρ := by
  intro g
  obtain ⟨z,ha,he,hl⟩ := l g
  let p := g.point g.t
  let i := index g.reciprocal
  let F := fun t => ((1-‖z t‖^2 : ℝ) : ℂ) * v.f i p (z t)
  have h0 : z g.t ∈ ball (0:ℂ) 1 := by simp [he]
  have hb : ∀ᶠ t in 𝓝 g.t, z t ∈ ball (0:ℂ) 1 :=
    ha.continuousAt.eventually (isOpen_ball.mem_nhds h0)
  have hv : ∀ᶠ t in 𝓝 g.t, ‖value ρ g t‖ = ‖F t‖ := by
    filter_upwards [hl,hb] with t ht hu
    have w := congrArg norm (v.frame i (g.point g.t) (z t) hu)
    rw [norm_mul, v.unit _ _ hu,one_mul,ht] at w
    exact w
  have ne : F g.t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [← hv.self_of_nhds]
    exact norm_ne_zero_iff.mpr (value_ne d g).self_of_nhds
  have hf : AnalyticAt ℂ (v.f i p) (z g.t) :=
    (v.hol i p).analyticAt (isOpen_ball.mem_nhds h0)
  have h₁ : ContDiffAt ℝ ∞ (fun t => ((1-‖z t‖^2 : ℝ) : ℂ)) g.t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp g.t
      (contDiffAt_const.sub (smooth_sq (ha.contDiffAt.restrict_scalars ℝ)))
  have h₂ : ContDiffAt ℝ ∞ F g.t := h₁.mul ((hf.comp ha).contDiffAt.restrict_scalars ℝ)
  apply (smooth_norm h₂ ne).congr_of_eventuallyEq
  filter_upwards [hv] with t ht
  exact congrArg Complex.ofReal ht

#print axioms Lifts.metric
end
end Bolza.Geo.MonicDisks
