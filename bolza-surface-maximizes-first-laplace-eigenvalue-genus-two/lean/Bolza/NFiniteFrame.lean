import NFiniteChart

/-! # Reading the unit phase from the two monic differentials

In a centered disk the coefficient of each pulled-back differential is
holomorphic. At every finite point the first differential is nonzero,
including in the ramification parameter. At infinity use the second one.
This recovers a measurable phase without differentiating a measurable family.
-/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Filter Topology Poincare
open Crossing.DiskOps
open scoped ContDiff
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)
    {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
    (j : X → Point)
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = m.disks.cover (j x) z)

include cov in
theorem scalar_form (i : Fin 2) (x : X) :
    localF c 1 (fun y => m.phase (j y) 0 * rawOmega ρ i (j y)) x =ᶠ[𝓝 (0:ℂ)]
      m.form i (j x) := by
  have pos : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  filter_upwards [ball_mem_nhds (0:ℂ) pos,m.at_origin j cov x] with z hz hcov
  change j (p x z) = m.cover (j x) z at hcov
  have h := Quasi.QCenter.small_ball (ball_subset_closedBall hz)
  have gn := gap_ne (show ‖z‖ < 1 by simpa only [mem_ball,dist_zero_right] using h)
  have g : ((1-‖z‖^2 : ℝ) : ℂ) = gap z := by
    rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.ofReal_one]
  have s : m.phase (j x) z = m.phase (j (p x z)) 0 * Center.phase c x z := by
    rw [phase,phase,m.velocity_change c j cov x z hz,
      ← hcov,m.center,g,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,Complex.ofReal_one]
    field_simp
    ring
  have e := m.frame i (j x) z
  rw [s,← hcov,g] at e
  rw [localF,Center.transition,deriv_shift h,pow_one]
  field_simp
  linear_combination e

include cov in
theorem scalar_form_reg (i : Fin 2) :
    Reg c ∞ 1 (fun y => m.phase (j y) 0 * rawOmega ρ i (j y)) := by
  intro x
  have a : ContDiffAt ℝ ∞ (m.form i (j x)) 0 :=
    (m.analytic i (j x) (mem_ball_self one_pos)).contDiffAt.restrict_scalars ℝ
  exact a.congr_of_eventuallyEq (m.scalar_form c j cov i x)

include cov in
theorem scalar_form_low (i : Fin 2) :
    L c 1 (fun y => m.phase (j y) 0 * rawOmega ρ i (j y)) = 0 := by
  funext x
  rw [L,D_at _ (m.scalar_form c j cov i x),
    bar_hol (m.analytic i (j x) (mem_ball_self one_pos)).differentiableAt,neg_zero]
  rfl

include m in
theorem first_nonzero (x : Point) (hx : x ≠ none) : rawOmega ρ 0 x ≠ 0 := by
  have hr : (Real.sqrt (ρ x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.positive x)).ne'
  rcases x with _|q
  · exact (hx rfl).elim
  by_cases h : q.y = 0
  · obtain ⟨e,k⟩ := rawOmega_branch ρ 0 q h
    rw [e,show (0 : Fin 2).val = 0 by rfl,pow_zero,one_mul]
    exact div_ne_zero (div_ne_zero two_ne_zero k) hr
  · rw [rawOmega,if_neg hx,if_neg (show ordinate (some q) ≠ 0 from h),
      show (0 : Fin 2).val = 0 by rfl,pow_zero]
    exact div_ne_zero (div_ne_zero one_ne_zero h) hr

variable [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

include c cov meas in
theorem phase_meas (mj : Measurable j) : Measurable (fun x => m.phase (j x) 0) := by
  classical
  have a (i : Fin 2) : Measurable (fun y => m.phase (j y) 0 * rawOmega ρ i (j y)) :=
    Reg.measurable (c:=c) (n:=1) meas (fun x => (m.scalar_form_reg c j cov i x).of_le (by simp))
  have b (i : Fin 2) : Measurable (fun y => rawOmega ρ i (j y)) :=
    (rawOmega_measurable ρ SheetArea.pointX SheetArea.pointY m.density.meas SheetArea.infinity i).comp mj
  have h : Measurable (fun x => if j x = none then
      m.phase (j x) 0 * rawOmega ρ 1 (j x) / rawOmega ρ 1 (j x) else
      m.phase (j x) 0 * rawOmega ρ 0 (j x) / rawOmega ρ 0 (j x)) :=
    Measurable.ite (mj SheetArea.infinity) ((a 1).div (b 1)) ((a 0).div (b 0))
  convert h using 1
  funext x
  by_cases e : j x = none
  · have hr : (Real.sqrt (ρ none) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.positive none)).ne'
    simp only [e,if_true,(rawOmega_infinity ρ).2]
    exact (mul_div_cancel_right₀ _ (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hr)).symm
  · simp only [e,if_false]
    exact (mul_div_cancel_right₀ _ (m.first_nonzero _ e)).symm

#print axioms scalar_form_reg
#print axioms scalar_form_low
#print axioms phase_meas
end
end Bolza.Geo.HyperbolicData
