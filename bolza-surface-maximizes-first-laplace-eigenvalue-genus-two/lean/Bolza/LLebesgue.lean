import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Radial averaging at a Lebesgue point

The scale parameter is the squared Euclidean radius. The normalization
is therefore the reciprocal of this parameter in the complex plane.
The error at a Lebesgue point is dominated by the area of the unit disk
times the unweighted average oscillation on a shrinking disk.
-/
namespace Bolza.WeakRank
open MeasureTheory Filter Topology Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem radial_mass (g : ℝ → ℝ) (a : ℂ) {δ : ℝ} (p : 0 < δ) :
    (∫ z : ℂ, g (‖z-a‖^2 / δ) / δ) = ∫ z : ℂ, g (‖z‖^2) := by
  rw [integral_div,integral_sub_right_eq_self (fun z : ℂ => g (‖z‖^2 / δ)) a]
  have k := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ)
    (fun z => g (‖z‖^2)) (Real.sqrt_nonneg δ)
  have e (z : ℂ) : ‖(Real.sqrt δ)⁻¹ • z‖^2 = ‖z‖^2 / δ := by
    rw [norm_smul,mul_pow,norm_inv,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow,Real.sq_sqrt p.le,div_eq_inv_mul]
  simp only [e,Complex.finrank_real_complex,Real.sq_sqrt p.le,smul_eq_mul] at k
  rw [k,mul_div_cancel_left₀ _ p.ne']

private theorem radial_error {H : ℂ → ℂ} (h : Integrable H) {g : ℝ → ℝ}
    (cont : Continuous g) (pos : ∀ t, 0 ≤ g t) (bound : ∀ t, g t ≤ 1)
    (cut : ∀ t, 0.4 ≤ t → g t = 0) (a : ℂ) {δ : ℝ} (p : 0 < δ) :
    ‖(∫ z : ℂ, ((g (‖z-a‖^2 / δ) / δ : ℝ) : ℂ) * H z) -
      ((∫ z : ℂ, g (‖z‖^2) : ℝ) : ℂ) * H a‖ ≤
      volume.real (ball (0 : ℂ) 1) * ⨍ z in closedBall a (Real.sqrt δ), ‖H z - H a‖ := by
  let S := closedBall a (Real.sqrt δ)
  let W := fun z : ℂ => ((g (‖z-a‖^2 / δ) / δ : ℝ) : ℂ)
  have outside (z) (n : z ∉ S) : W z = 0 := by
    have lt : Real.sqrt δ < ‖z-a‖ := by
      simpa only [S,mem_closedBall,dist_eq_norm,not_le] using n
    have k : δ < ‖z-a‖^2 := (Real.sqrt_lt p.le (norm_nonneg _)).mp lt
    have t := (one_lt_div p).mpr k
    simp [W,cut _ (show 0.4 ≤ ‖z-a‖^2 / δ by linarith only [t])]
  have wcont : Continuous W :=
    Complex.continuous_ofReal.comp ((cont.comp
      (((continuous_id.sub continuous_const).norm.pow 2).div_const δ)).div_const δ)
  have wb (z) : ‖W z‖ ≤ δ⁻¹ := by
    unfold W
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (pos _) p.le),← one_div]
    exact div_le_div_of_nonneg_right (bound _) p.le
  have restrict (F : ℂ → ℂ) : (∫ z, W z * F z) = ∫ z in S, W z * F z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [outside z hz,zero_mul]
  have mc : (∫ z, W z * H a) = ((∫ z : ℂ, g (‖z‖^2) : ℝ) : ℂ) * H a := by
    rw [integral_mul_const]
    unfold W
    rw [integral_complex_ofReal,radial_mass g a p]
  have ih : Integrable H (volume.restrict S) := h.restrict
  have ia : Integrable (fun _ : ℂ => H a) (volume.restrict S) :=
    integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)
  have sub := (ih.sub ia).norm
  have it := sub.const_mul (δ⁻¹)
  have b : ‖∫ z in S, W z * H z - W z * H a‖ ≤ ∫ z in S, δ⁻¹ * ‖H z - H a‖ := by
    apply norm_integral_le_of_norm_le it
    exact Eventually.of_forall fun z => by
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right (wb z) (norm_nonneg _)
  have r : 0 < volume.real (ball (0:ℂ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [← mc,restrict H,restrict (fun _ => H a),
    ← integral_sub (ih.bdd_mul wcont.aestronglyMeasurable ⟨_,wb⟩)
      (ia.bdd_mul wcont.aestronglyMeasurable ⟨_,wb⟩)]
  refine b.trans_eq ?_
  rw [integral_const_mul,setAverage_eq,smul_eq_mul,
    Measure.addHaar_real_closedBall volume a (Real.sqrt_nonneg _),
    Complex.finrank_real_complex,Real.sq_sqrt p.le]
  unfold S
  field_simp
  ac_rfl

theorem ae_radial {H : ℂ → ℂ} (h : Integrable H) {g : ℝ → ℝ}
    (smooth : ContDiff ℝ 2 g) (pos : ∀ t, 0 ≤ g t) (bound : ∀ t, g t ≤ 1)
    (cut : ∀ t, 0.4 ≤ t → g t = 0) :
    ∀ᵐ a ∂volume, Tendsto (fun δ : ℝ => ∫ z : ℂ, ((g (‖z-a‖^2 / δ) / δ : ℝ) : ℂ) * H z)
      (𝓝[>] 0) (𝓝 (((∫ z : ℂ, g (‖z‖^2) : ℝ) : ℂ) * H a)) := by
  have sr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with δ p
      exact Real.sqrt_pos.mpr p
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
    h.locallyIntegrable] with a k
  have l := (k.comp ((Besicovitch.tendsto_filterAt volume a).comp sr)).const_mul
    (volume.real (ball (0:ℂ) 1))
  rw [mul_zero] at l
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l)
  filter_upwards [self_mem_nhdsWithin] with δ p
  exact radial_error h smooth.continuous pos bound cut a p

#print axioms radial_mass
#print axioms ae_radial
end
end Bolza.WeakRank
