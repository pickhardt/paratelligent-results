import CSFirst
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The variational set on compact spaces of finite positive area

Distance functions give global Lipschitz tests. If every centered distance
function had variance zero, almost every point would have the same distance
to each member of a countable dense set. Those distances separate points.
This contradicts the absence of atoms of two-dimensional Hausdorff measure.
-/
namespace Klein.Hexagonal
open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [IsFiniteMeasure (μH[2] : Measure X)]

theorem energy_integrable {f : X → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) :
    Integrable (fun x => slope f x ^ 2) μH[2] := by
  apply Integrable.of_mem_Icc 0 ((K : ℝ) ^ 2) ((slope_measurable h).pow_const 2).aemeasurable
  exact Eventually.of_forall (fun x => ⟨sq_nonneg _, pow_le_pow_left₀ (slope_nonneg f x) (slope_le h x) 2⟩)

variable [CompactSpace X]

theorem of_mean_zero {f : X → ℝ} {K : ℝ≥0} (h : LipschitzWith K f)
    (mean : ∫ x, f x ∂μH[2] = 0) (pos : 0 < ∫ x, f x ^ 2 ∂μH[2]) : Test f :=
  ⟨⟨K,h⟩, h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (h.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    energy_integrable h, mean, pos⟩

def offset (z : X) : ℝ := (∫ x, dist x z ∂μH[2]) / (μH[2] : Measure X).real univ

def centered (z x : X) := dist x z - offset z

omit [IsFiniteMeasure (μH[2] : Measure X)] [CompactSpace X] in
theorem centered_lip (z : X) : LipschitzWith 1 (centered z) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simpa only [centered, Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using
    (show |(dist x z - offset z) - (dist y z - offset z)| ≤ dist x y by
      rw [sub_sub_sub_cancel_right]; exact abs_dist_sub_le x y z)

variable [NeZero (μH[2] : Measure X)]

theorem centered_mean (z : X) : ∫ x, centered z x ∂μH[2] = 0 := by
  have h : Integrable (fun x => dist x z) μH[2] :=
    (continuous_id.dist continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold centered
  rw [integral_sub h (integrable_const _), integral_const, smul_eq_mul, offset,
    mul_div_cancel₀ _ (measureReal_univ_pos (μ := (μH[2] : Measure X))).ne',sub_self]

theorem centered_test (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [IsFiniteMeasure (μH[2] : Measure X)] [NeZero (μH[2] : Measure X)] :
    ∃ z : X, Test (centered z) := by
  let μ := (μH[2] : Measure X)
  haveI : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne _)
  haveI : Nonempty X := by
    obtain ⟨x,_⟩ := (Eventually.of_forall (f := ae μ) (fun _ => True.intro)).exists
    exact ⟨x⟩
  obtain ⟨seq,dense⟩ := exists_dense_seq X
  by_contra! no
  have eq : ∀ᵐ x ∂μ, ∀ n, dist x (seq n) = offset (seq n) := by
    apply ae_all_iff.mpr
    intro n
    have t := centered_lip (seq n)
    have m : Integrable (fun x => centered (seq n) x ^ 2) μ :=
      (t.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have a : ∫ x, centered (seq n) x ^ 2 ∂μ = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (integral_nonneg fun _ => sq_nonneg _)
      intro pos
      exact no _ (of_mean_zero t (centered_mean _) pos)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) m).mp a] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  obtain ⟨p,hp⟩ := eq.exists
  haveI : NoAtoms μ := Measure.noAtoms_hausdorff X (by norm_num : (0:ℝ) < 2)
  have ne : ∀ᵐ x ∂μ, x ≠ p := by
    rw [ae_iff]
    simp
  obtain ⟨q,hq,h⟩ := (eq.and ne).exists
  have D : dist q = dist p := dense.equalizer (continuous_const.dist continuous_id)
    (continuous_const.dist continuous_id) (funext fun n => (hq n).trans (hp n).symm)
  exact h (dist_eq_zero.mp ((congrFun D p).trans (dist_self p)))

omit [CompactSpace X] [NeZero (μH[2] : Measure X)] in
/-- Quantitative test by a centered distance. -/
theorem variance_bound {z : X} (t : Test (centered z)) :
    first X * (∫ x, centered z x ^ 2 ∂μH[2]) ≤ (μH[2] : Measure X).real univ := by
  have upper := (le_div_iff₀ t.positive).mp t.upper
  apply upper.trans
  have e : ∫ _ : X, (1 : ℝ) ∂μH[2] = (μH[2] : Measure X).real univ := by
    rw [integral_const,smul_eq_mul,mul_one]
  rw [←e]
  apply integral_mono t.energy (integrable_const _)
  intro x
  simpa using pow_le_pow_left₀ (slope_nonneg (centered z) x) (slope_le (centered_lip z) x) 2

#print axioms centered_test
#print axioms variance_bound
end
end Klein.Hexagonal
