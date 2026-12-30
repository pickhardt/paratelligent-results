import PBack
import PFinite
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Smooth excision

Multiplying the primitive by a cutoff leaves the differential unchanged on
the prescribed compact part of the affine chart. Beyond the transition
annulus the corrected differential vanishes.
-/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology Metric InfinityChart
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

def cut (d : ContDiffBump (0:ℂ)) (w : Point → ℂ) (r : Point) : ℂ :=
  (1 - d (abscissa r)) • w r

variable {d : ContDiffBump (0:ℂ)} {w : Point → ℂ}

private theorem inner {r : Point} (h : ‖abscissa r‖ < d.rIn) : cut d w r = 0 := by
  have b : abscissa r ∈ closedBall (0:ℂ) d.rIn := by
    rw [mem_closedBall,dist_zero_right]; exact h.le
  rw [cut,d.one_of_mem_closedBall b,sub_self,zero_smul]

private theorem outer {r : Point} (h : d.rOut < ‖abscissa r‖) : cut d w r = w r := by
  have b : d.rOut ≤ dist (abscissa r) (0:ℂ) := by rw [dist_zero_right]; exact h.le
  rw [cut,d.zero_of_le_dist b,sub_zero,one_smul]

theorem unchanged (f : Diff) (r : Point) (hr : P (abscissa r) ≠ 0)
    (h : ‖abscissa r‖ < d.rIn) (v : ℂ) :
    corrected f (cut d w) r v = v * f (abscissa r) (ordinate r) := by
  have e : cut d w ∘ LocalX.chart r =ᶠ[𝓝 (abscissa r)] fun _ => (0:ℂ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with z hz
    exact inner (by rw [(local_coords r hr z).1]; exact hz)
  rw [corrected,e.fderiv_eq]
  simp

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {F : ℂ → ℂ} {f : Diff}
  {A : ℝ} (ha : 0 < A)
  (good : ∀ x y : ℂ, A < ‖x‖ → y^2 = P x → Patch p q F f (back x y))
  (inside : A < d.rIn)
include ha good inside

theorem cut_smooth (g : CurveGerm) (h : g.point g.t ≠ none) :
    ContDiffAt ℝ ∞ (cut d (lift q F) ∘ g.point) g.t := by
  obtain ⟨a,b⟩ := finite_coordinates g h
  rcases lt_or_ge ‖abscissa (g.point g.t)‖ d.rIn with small|big
  · refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [a.continuousAt.norm.eventually (gt_mem_nhds small)] with z hz
    exact inner hz
  have i : ContDiffAt ℝ ∞ (abscissa ∘ g.point) g.t := a.contDiffAt.restrict_scalars ℝ
  have j : ContDiffAt ℝ ∞ (lift q F ∘ g.point) g.t :=
    (lift_analytic ha good a b (inside.trans_le big)).contDiffAt.restrict_scalars ℝ
  have k : ContDiffAt ℝ ∞ (d ∘ (abscissa ∘ g.point)) g.t := d.contDiffAt.comp _ i
  exact (contDiffAt_const (c:=(1:ℝ)) |>.sub k).smul j

theorem vanish (r : Point) (hr : P (abscissa r) ≠ 0)
    (h : d.rOut < ‖abscissa r‖) (v : ℂ) :
    corrected f (cut d (lift q F)) r v = 0 := by
  have e : cut d (lift q F) ∘ LocalX.chart r =ᶠ[𝓝 (abscissa r)] lift q F ∘ LocalX.chart r := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact outer (by rw [(local_coords r hr z).1]; exact hz)
  have a := lift_deriv ha good r hr ((inside.trans d.rIn_lt_rOut).trans h)
  rw [corrected,e.fderiv_eq,(a.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact sub_self _

#print axioms unchanged
#print axioms cut_smooth
#print axioms vanish
end
end Bolza.Geo.Pole
