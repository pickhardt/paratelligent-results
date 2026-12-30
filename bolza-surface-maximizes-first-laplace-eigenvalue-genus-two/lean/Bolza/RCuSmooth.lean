import RCuPatch

/-! # Smooth correction and its two constant regions -/
namespace Bolza.Geo.Pole.Radial
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology InfinityChart Metric
open scoped ContDiff
open private Bolza.Geo.Pole.inner Bolza.Geo.Pole.outer from PCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16500

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {G : ℂ → ℂ} {g : Diff}
    (C : Radial p q G g)

def H (t : ℂ) : ℂ := C.d ‖t‖ • G t

def w := cut C.D (lift q C.H)

def α := corrected g C.w

theorem inner_eq (r : Point) (hr : P (abscissa r) ≠ 0) (small : ‖abscissa r‖ < C.D.rIn)
    (v : ℂ) : C.α r v = v * g (abscissa r) (ordinate r) :=
  unchanged g r hr small v

theorem analytic {γ : ℂ → Point} {t : ℂ} (a : AnalyticAt ℂ (abscissa ∘ γ) t)
    (b : AnalyticAt ℂ (ordinate ∘ γ) t) (big : C.A < ‖abscissa (γ t)‖) :
    AnalyticAt ℂ (radialParam q ∘ γ) t := by
  have j := back_analytic a b (norm_pos_iff.mp (C.pos.trans big))
  let u := fun z => back (abscissa (γ z)) (ordinate (γ z))
  exact (C.good _ _ big (curve_eq (γ t))).parameter.comp (f:=u) (x:=t) j

theorem smooth (l : CurveGerm) (h : l.point l.t ≠ none) :
    ContDiffAt ℝ ∞ (C.w ∘ l.point) l.t := by
  obtain ⟨a,b⟩ := finite_coordinates l h
  rcases lt_or_ge ‖abscissa (l.point l.t)‖ C.D.rIn with small|big
  · refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [a.continuousAt.norm.eventually (gt_mem_nhds small)] with z hz
    exact Bolza.Geo.Pole.inner hz
  have i : ContDiffAt ℝ ∞ (abscissa ∘ l.point) l.t := a.contDiffAt.restrict_scalars ℝ
  have j : ContDiffAt ℝ ∞ (lift q G ∘ l.point) l.t :=
    (lift_analytic C.pos C.good a b (C.start.trans_le big)).contDiffAt.restrict_scalars ℝ
  have k : ContDiffAt ℝ ∞ (C.D ∘ (abscissa ∘ l.point)) l.t := C.D.contDiffAt.comp _ i
  have s : ContDiffAt ℝ ∞ (radialParam q ∘ l.point) l.t :=
    (C.analytic a b (C.start.trans_le big)).contDiffAt.restrict_scalars ℝ
  have n := (C.recover _ (C.start.trans_le big)).1
  have m := C.d.contDiffAt.comp l.t (s.norm ℝ n)
  exact (contDiffAt_const (c:=(1:ℝ)) |>.sub k).smul (m.smul j)

theorem chart_cont (r : Point) (hr : P (abscissa r) ≠ 0)
    (big : C.A < ‖abscissa r‖) :
    Tendsto (radialParam q ∘ LocalX.chart r) (𝓝 (abscissa r)) (𝓝 (radialParam q r)) := by
  have x : AnalyticAt ℂ (abscissa ∘ LocalX.chart r) (abscissa r) := by
    rw [show abscissa ∘ LocalX.chart r = id from funext fun z => (local_coords r hr z).1]
    exact analyticAt_id
  have y : AnalyticAt ℂ (ordinate ∘ LocalX.chart r) (abscissa r) := by
    rw [show ordinate ∘ LocalX.chart r = LocalX.root r from funext fun z => (local_coords r hr z).2]
    exact LocalX.analytic r hr
  have h := (C.analytic x y (by rw [LocalX.center r hr]; exact big)).continuousAt
  simpa only [ContinuousAt,Function.comp_apply,LocalX.center r hr] using h

theorem untouched (r : Point) (hr : P (abscissa r) ≠ 0) (big : C.A < ‖abscissa r‖)
    (out : C.d.rOut < ‖radialParam q r‖) (v : ℂ) :
    C.α r v = v * g (abscissa r) (ordinate r) := by
  have e : C.w ∘ LocalX.chart r =ᶠ[𝓝 (abscissa r)] fun _ => (0:ℂ) := by
    have k := (continuous_norm.continuousAt.tendsto.comp (C.chart_cont r hr big)).eventually (lt_mem_nhds out)
    filter_upwards [k] with z hz
    have n : C.d.rOut ≤ dist ‖radialParam q (LocalX.chart r z)‖ (0:ℝ) := by
      rw [dist_zero_right,Real.norm_eq_abs,abs_norm]
      exact le_of_lt hz
    change (1-C.D (abscissa (LocalX.chart r z))) •
      (C.d ‖radialParam q (LocalX.chart r z)‖ • lift q G (LocalX.chart r z)) = 0
    rw [C.d.zero_of_le_dist n,zero_smul,smul_zero]
  rw [α,corrected,e.fderiv_eq]
  simp

theorem zero (r : Point) (hr : P (abscissa r) ≠ 0)
    (big : C.D.rOut < ‖abscissa r‖) (inn : ‖radialParam q r‖ < C.d.rIn)
    (v : ℂ) : C.α r v = 0 := by
  have b := (C.start.trans C.D.rIn_lt_rOut).trans big
  have e : C.w ∘ LocalX.chart r =ᶠ[𝓝 (abscissa r)] lift q G ∘ LocalX.chart r := by
    have k := (continuous_norm.continuousAt.tendsto.comp (C.chart_cont r hr b)).eventually (gt_mem_nhds inn)
    filter_upwards [k,continuous_norm.continuousAt.eventually (lt_mem_nhds big)] with z hz h
    have n : ‖radialParam q (LocalX.chart r z)‖ ∈ closedBall (0:ℝ) C.d.rIn := by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_norm]
      exact le_of_lt hz
    have o : C.D.rOut < ‖abscissa (LocalX.chart r z)‖ := by rw [(local_coords r hr z).1]; exact h
    rw [Function.comp_apply,w,Bolza.Geo.Pole.outer o]
    change C.d ‖radialParam q (LocalX.chart r z)‖ • lift q G (LocalX.chart r z) =
      lift q G (LocalX.chart r z)
    rw [C.d.one_of_mem_closedBall n,one_smul]
  have a := lift_deriv C.pos C.good r hr b
  rw [α,corrected,e.fderiv_eq,(a.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact sub_self _

#print axioms smooth
#print axioms untouched
#print axioms zero
end
end Bolza.Geo.Pole.Radial
