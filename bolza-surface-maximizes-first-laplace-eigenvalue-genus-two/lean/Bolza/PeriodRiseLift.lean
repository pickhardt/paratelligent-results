import PeriodPath
import PeriodNormRegular
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Local transport of the reference loops. Leave the x coordinate
fixed. The inverse square root that equals 1 at z = 0 determines a
continuous lift on a common parameter neighborhood of the whole cycle.
The lift is closed and stays away from all branch points there. -/
namespace Bolza.PC.Cycle
open MeasureTheory Filter Topology Set
noncomputable section
set_option maxHeartbeats 1600000
variable (γ : Cycle) (a : Parameters)

def moving (z : ℂ) (t : ℝ) :=
  γ.y t / (1 + z * γ.ratio a t)^(-1/2:ℂ)

theorem moving_zero (t : ℝ) : γ.moving a 0 t = γ.y t := by
  simp [moving]

theorem moving_closed (z : ℂ) : γ.moving a z 1 = γ.moving a z 0 := by
  simp only [moving,ratio,γ.closedX,γ.closedY]

theorem moving_equation (z : ℂ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    γ.moving a z t ^ 2 = a.poly z (γ.x t) := by
  rw [moving,div_pow,← Complex.cpow_nat_mul,
    show ((2:ℕ):ℂ) * (-1/2:ℂ) = -1 by norm_num, Complex.cpow_neg_one,div_inv_eq_mul,
    Parameters.poly,← γ.equation t ht, ratio]
  have hy := γ.y_ne t ht
  field_simp

theorem moving_integral (z : ℂ) (j : ℕ) :
    (∫ t in Ioc (0:ℝ) 1, deriv γ.x t * (γ.x t ^ j) / γ.moving a z t) =
      (∫ t in Ioc (0:ℝ) 1, γ.form j 0 t * (1 + z * γ.ratio a t)^(-1/2:ℂ)) := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  simp only [form,alpha,moving,zpow_natCast,Nat.cast_zero,mul_zero,zero_add,
    zpow_neg_one,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem y_diff (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ γ.y t := by
  obtain ⟨f,d,x⟩ := γ.lift t ht
  exact ((d.diff.restrictScalars ℝ).comp t (γ.diff t ht)).congr_of_eventuallyEq x

theorem ratio_diff (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (γ.ratio a) t := by
  have d := γ.diff t ht
  exact (((d.pow 3).const_mul a.b).add
    (((d.pow 2).const_mul a.c).add_const a.e)).div
    ((γ.y_diff t ht).pow 2) (pow_ne_zero _ (γ.y_ne t ht))

/-- A closed lift on the deformed fiber. Joint continuity is stated
at every point of the parameter slice, including the two endpoints. -/
structure ClosedLift (z : ℂ) : Prop where
  closed : γ.moving a z 1 = γ.moving a z 0
  nonzero : ∀ t ∈ Icc (0:ℝ) 1, γ.moving a z t ≠ 0
  equation : ∀ t ∈ Icc (0:ℝ) 1, γ.moving a z t ^ 2 = a.poly z (γ.x t)
  cont : ContinuousOn (γ.moving a z) (Icc (0:ℝ) 1)
  diff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (γ.moving a z) t
  joint : ∀ t ∈ Icc (0:ℝ) 1,
    ContinuousAt (fun w : ℂ × ℝ => γ.moving a w.1 w.2) (z,t)

theorem closed_lift {z : ℂ} (small : ∀ t ∈ Icc (0:ℝ) 1, ‖z * γ.ratio a t‖ < 1) :
    γ.ClosedLift a z := by
  have slit (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1 + z * γ.ratio a t ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact small t ht
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (1 + z * γ.ratio a t)^(-1/2:ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (slit t ht)))
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ (γ.moving a z) t := by
    have g : DifferentiableAt ℝ (fun u => 1 + z * γ.ratio a u) t :=
      ((γ.ratio_diff a t ht).const_mul z).const_add 1
    have p := (Complex.hasStrictDerivAt_cpow_const (c := (-1/2:ℂ)) (slit t ht)).hasDerivAt
    have q := (p.differentiableAt.restrictScalars ℝ).comp t g
    exact (γ.y_diff t ht).div q (nz t ht)
  refine ⟨γ.moving_closed a z,fun t ht => div_ne_zero (γ.y_ne t ht) (nz t ht),
    γ.moving_equation a z,fun t ht => (d t ht).continuousAt.continuousWithinAt,d,?_⟩
  intro t ht
  have s : ContinuousAt (Prod.snd : ℂ × ℝ → ℝ) (z,t) := continuousAt_snd
  have cv := (γ.ratio_diff a t ht).continuousAt.comp s
  have cy := (γ.y_diff t ht).continuousAt.comp s
  have r : ContinuousAt (fun w : ℂ × ℝ => 1 + w.1 * γ.ratio a w.2) (z,t) :=
    continuousAt_const.add (continuousAt_fst.mul cv)
  exact cy.div
    (r.cpow continuousAt_const (slit t ht)) (nz t ht)

theorem lift_near : ∀ᶠ z : ℂ in 𝓝 0, γ.ClosedLift a z ∧
    ∀ j : ℕ, (∫ t in Ioc (0:ℝ) 1, deriv γ.x t * (γ.x t ^ j) / γ.moving a z t) =
      (∫ t in Ioc (0:ℝ) 1, γ.form j 0 t * (1 + z * γ.ratio a t)^(-1/2:ℂ)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (γ.ratio_cont a)
  have v : Continuous (fun z : ℂ => ‖z‖ * B) := continuous_norm.mul continuous_const
  have near : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ * B < 1 :=
    v.continuousAt.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ * B < 1 by norm_num))
  filter_upwards [near] with z hz
  refine ⟨γ.closed_lift a ?_, γ.moving_integral a z⟩
  intro t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _)).trans_lt hz

#print axioms moving_zero
#print axioms lift_near
end
end Bolza.PC.Cycle
