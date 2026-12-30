import WStokesForms
import WAreaColumns
import WAtlas

/-! # Analytic representatives lie in the weak kernel

The normalized Beltrami components use the squared phase of the chosen
change of center. Undoing it recovers a global quadratic form. Stokes
against an arbitrary weight-one test gives the weak equation. -/
namespace Bolza.Poincare.Center
open Tube Complex Metric Filter Topology MeasureTheory Quasi.Weight Lowering
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    (c : Tube.Centered p)

def square (x : X) (z : ℂ) := phase c x z ^ 2

omit [MeasurableSpace X] in
theorem square_unit (x : X) (z : ℂ) : ‖square c x z‖ = 1 := by
  rw [square,norm_pow]
  by_cases e : z ∈ ball (0:ℂ) 1
  · rw [unit c x e,one_pow]
  · rw [phase,dif_neg e,norm_one,one_pow]

omit [MeasurableSpace X] in
theorem phase_atlas : PhaseAtlas p (square c) := by
  intro x z hz
  exact ⟨phase c x z,rfl,fun _ hw => change c x (Quasi.QCenter.small_ball
    (ball_subset_closedBall hz)) hw⟩

private theorem disk_pos : 0 < diskRadius := by
  rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)

omit [MeasurableSpace X] in
theorem recover (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) diskRadius)
    {b d : ℂ} (h : star d = express (square c x z) z b) :
    4 * b = deriv (transition c x z) z ^ 2 * (4 * d) := by
  have m := Quasi.QCenter.small_ball (ball_subset_closedBall hz)
  have u := unit c x m
  have r : phase c x z * conj (phase c x z) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,u]; norm_num
  have f := congrArg star h
  rw [star_star,express,Complex.real_smul,star_mul',star_mul',star_star,square] at f
  have k : gap z = ((1-‖z‖^2 : ℝ) : ℂ) := by
    rw [gap,mul_conj,normSq_eq_norm_sq,ofReal_sub,ofReal_one]
  simp only [Complex.star_def,Complex.conj_ofReal,map_pow,ofReal_pow,← k] at f
  rw [transition,deriv_shift m,f]
  have gn := gap_ne (show ‖z‖ < 1 by simpa only [mem_ball,dist_zero_right] using m)
  rw [show conj (gap z) = gap z by rw [k,conj_ofReal],div_pow,div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero 2 gn)]
  linear_combination -4 * b * gap z ^ 2 * (phase c x z * conj (phase c x z) + 1) * r

variable {c} {μ : Measure X} {s : Stokes c μ} (d : (atlas c s).Core)

theorem analytic_mem {u : L μ} {v : X → ℂ} (rep : (u : X → ℂ) =ᵐ[μ] v)
    (hol : AnalyticSection p (square c) v) : u ∈ d.diskTests.toLowering.harmonic := by
  choose H A B C using hol
  let F (x : X) (z : ℂ) := 4 * H x z
  have an (x : X) : AnalyticAt ℂ (F x) 0 :=
    analyticAt_const.fun_mul (A x 0 (mem_closedBall_self disk_pos.le))
  have hf : (atlas c s).Form 2 F := by
    refine ⟨fun x => ((an x).contDiffAt).restrict_scalars ℝ,fun x => ?_⟩
    filter_upwards [ball_mem_nhds (0:ℂ) disk_pos] with z hz
    exact recover c x hz ((B (p x z)).symm.trans (C x z hz))
  have k (x : X) : lower (F x) 0 = 0 := by
    rw [lower,bar_hol (an x).differentiableAt,mul_zero]
  rw [Lowering.harmonic_iff,d.diskTests.weak_iff]
  intro t
  have m : Integrable (fun x => ⟪u x,raised (d.chart t x)⟫_ℝ) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) u (d.diskTests.adjValue t)).congr
    filter_upwards [d.diskTests.adjValue_ae t] with x h
    rw [h]
    rfl
  symm
  refine ((atlas c s).equal ((atlas c s).second hf (d.form t)) ?_ m).2
  filter_upwards [rep,Lp.coeFn_zero ℂ 2 μ] with x e e'
  have y : star (F x 0 / 4) = v x := by
    rw [B x,show F x 0 / 4 = H x 0 by unfold F; ring]
  rw [flux2_identity ((hf.smooth x).differentiableAt le_rfl)
    ((d.form t).smooth x |>.differentiableAt le_rfl),k,y,e,e']
  simp

#print axioms square_unit
#print axioms phase_atlas
#print axioms analytic_mem
end
end Bolza.Poincare.Center
