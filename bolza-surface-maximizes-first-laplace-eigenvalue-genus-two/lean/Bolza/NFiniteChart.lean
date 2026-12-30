import GMonicPhase
import RealDerivative
import JLocalBase
import JChart
import JAdjBound
import JProduct

/-! # Differentiating a smooth function in the two frames

Near every point use the analytic chart of the hyperbolic metric, including
at the ramification points and infinity. At an ordinary point identify the
lift of the abscissa with the particular square root used to define the
derivative on the algebraic model. -/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Filter Topology Poincare
open Crossing.DiskOps
open scoped ContDiff
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 25000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

theorem smooth_pull (w : functions) (x : Point) :
    ContDiffAt ℝ ∞ (w ∘ m.cover x) 0 := by
  rcases m.charts x 0 (mem_ball_self one_pos) with
    ⟨u,v,hu,hv,e⟩ | ⟨u,v,hu,hv,_,e⟩
  · apply (functions.finite w hu hv (e.mono (fun _ h => h.1))).congr_of_eventuallyEq
    filter_upwards [e] with z hz
    rw [Function.comp_apply,hz.2.1]
  · apply (functions.reciprocal w hu hv (e.mono (fun _ h => h.1))).congr_of_eventuallyEq
    filter_upwards [e] with z hz
    rw [Function.comp_apply,hz.2.1]

private theorem front_lift (x : Point) (hx : P (abscissa x) ≠ 0) :
    ∃ u : ℂ → ℂ, u 0 = abscissa x ∧ HasDerivAt u (m.velocity x 0) 0 ∧
      m.cover x =ᶠ[𝓝 (0:ℂ)] LocalX.chart x ∘ u := by
  rcases m.charts x 0 (mem_ball_self one_pos) with
    ⟨u,v,hu,hv,e⟩ | ⟨u,v,_,_,h0,e⟩
  · obtain ⟨eq,at0,vel⟩ := e.self_of_nhds
    rw [m.center,basePoint_aff (u 0,v 0) eq] at at0
    have ux : u 0 = abscissa x := by rw [at0]; rfl
    have vy : v 0 = ordinate x := by rw [at0]; rfl
    have nv : v 0 ≠ 0 := by
      intro hv0
      exact hx (by rw [← ux,← eq,hv0]; norm_num)
    rw [if_neg nv] at vel
    refine ⟨u,ux,by rw [vel]; exact hu.differentiableAt.hasDerivAt,?_⟩
    have ht : ContinuousAt (LocalX.root x) (u 0) := by
      rw [ux]
      exact (LocalX.analytic x hx).continuousAt
    have nz : v 0 + (LocalX.root x ∘ u) 0 ≠ 0 := by
      rw [Function.comp_apply,ux,LocalX.root_center x hx,← vy,← two_mul]
      exact mul_ne_zero two_ne_zero nv
    filter_upwards [e,(hv.continuousAt.add (ht.comp hu.continuousAt)).eventually_ne nz]
      with z hz hn
    have h : v z ^ 2 = LocalX.root x (u z) ^ 2 :=
      hz.1.trans (LocalX.equation x hx (u z)).symm
    have r : v z = LocalX.root x (u z) := sub_eq_zero.mp
      ((mul_eq_zero.mp (show (v z + LocalX.root x (u z)) * (v z - LocalX.root x (u z)) = 0
        by rw [← sq_sub_sq,h,sub_self])).resolve_left hn)
    rw [hz.2.1,Function.comp_apply,LocalX.chart,r]
  · have q := e.self_of_nhds.2.1
    rw [m.center,Quintic.inf,if_pos h0,basePoint_none] at q
    exact (hx (by simp [q,P,abscissa])).elim

theorem wirtinger (w : functions) (x : Point) (hx : P (abscissa x) ≠ 0) :
    D (-Complex.I) (w ∘ m.cover x) 0 = 2 * m.phase x 0 * derivative ρ w x := by
  obtain ⟨u,ux,h,e⟩ := m.front_lift x hx
  have q : DifferentiableAt ℝ (w ∘ LocalX.chart x) (u 0) := by
    rw [ux]
    exact LocalX.differentiable x hx w
  have a : w ∘ m.cover x =ᶠ[𝓝 (0:ℂ)] (w ∘ LocalX.chart x) ∘ u := e.fun_comp w.val
  have hρ : (Real.sqrt (ρ x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.positive x)).ne'
  rw [D_at _ a,chain_hol h.differentiableAt q,h.deriv,ux,derivative_regular ρ w x hx,
    phase,m.center,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,Complex.ofReal_one]
  unfold D LocalX.D
  simp only [Function.comp_def]
  field_simp
  ring

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
    (j : X → Point)
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = m.disks.cover (j x) z)

include cov in
omit [TopologicalSpace X] in
theorem at_origin (x : X) : j ∘ p x =ᶠ[𝓝 (0:ℂ)] m.cover (j x) := by
  have pos : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  filter_upwards [ball_mem_nhds (0:ℂ) pos] with z hz
  exact (cov _ _ hz).trans (m.interior _ (Quasi.QCenter.small_ball (ball_subset_closedBall hz)))

include cov in
theorem scalar_reg (w : functions) : Reg c ∞ 0 (w ∘ j) := by
  intro x
  rw [zero]
  exact (m.smooth_pull w (j x)).congr_of_eventuallyEq ((m.at_origin j cov x).fun_comp w.val)

include cov in
theorem scalar_raise (w : functions) (x : X) (hx : P (abscissa (j x)) ≠ 0) :
    R c 0 (w ∘ j) x = 2 * m.phase (j x) 0 * derivative ρ w (j x) := by
  rw [R,zero]
  exact (D_at _ ((m.at_origin j cov x).fun_comp w.val)).trans (m.wirtinger w _ hx)

#print axioms scalar_reg
#print axioms scalar_raise
end
end Bolza.Geo.HyperbolicData
