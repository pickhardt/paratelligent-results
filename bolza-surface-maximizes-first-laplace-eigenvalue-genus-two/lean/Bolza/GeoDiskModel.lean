import GeoDiskPolar
import PeriodDiskBundle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The standard hyperbolic surface data imply the disk atlas required
by the period estimate. In a centered covering chart write q = 4 f dz².
With ρ = 4/(1-|z|²)² the magnitude of the harmonic Beltrami tensor is
|q|/ρ. The coefficient in a measurable unit frame need not have a
continuous phase. -/
namespace Bolza.PeriodDisk
open Real Metric MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1700000

variable {X H U V : Type} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def areaDensity (z : ℂ) := ENNReal.ofReal (4 / (1-‖z‖^2)^2)

theorem area_measurable : Measurable areaDensity := by
  unfold areaDensity
  fun_prop

/-- Centered covering charts, with the classical systole and the metric
and harmonic tensor laws. Covers are extended measurably off the disc. -/
structure Model (μ : Measure X) (bel : H → X → ℂ) where
  cover : X → ℂ → X
  center : ∀ x, cover x 0 = x
  meas : ∀ x, Measurable (cover x)
  systole : BolzaSystole cover
  area : ∀ x s, MeasurableSet s → s ⊆ ball (0:ℂ) 1 → InjOn (cover x) s →
    μ (cover x '' s) = ∫⁻ z in s, areaDensity z
  coeff : H →ₗ[ℝ] X → ℂ → ℂ
  hol : ∀ h x, DifferentiableOn ℂ (coeff h x) (ball 0 1)
  harmonic : ∀ h x z, z ∈ ball (0:ℂ) 1 →
    ‖bel h (cover x z)‖ = (1-‖z‖^2)^2 * ‖coeff h x z‖

namespace Model
variable {μ : Measure X} {bel : H → X → ℂ} (m : Model μ bel)

theorem at_center (h : H) (x : X) : ‖bel h x‖ = ‖m.coeff h x 0‖ := by
  simpa [m.center] using m.harmonic h x 0 (mem_ball_self (by norm_num))

/-- On the embedded patch the hyperbolic area on the disc pushes
forward to the restriction of the surface area. -/
theorem preserve (x : X) : MeasurePreserving (m.cover x)
    ((volume.restrict patch).withDensity areaDensity)
    (μ.restrict (m.cover x '' patch)) := by
  refine ⟨m.meas x,?_⟩
  ext s hs
  have ht := (m.meas x) hs
  have eq : m.cover x '' (m.cover x ⁻¹' s ∩ patch) = s ∩ (m.cover x '' patch) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,hp⟩,rfl⟩
      exact ⟨hz,z,hp,rfl⟩
    · rintro ⟨hy,z,hp,rfl⟩
      exact ⟨z,⟨hy,hp⟩,rfl⟩
  rw [Measure.map_apply (m.meas x) hs,withDensity_apply _ ht,Measure.restrict_restrict ht,
    Measure.restrict_apply hs,← eq,m.area x _ (ht.inter patch_measurable)
      (inter_subset_right.trans patch_small) ((m.systole.embedded x).mono inter_subset_right)]

theorem density (h : H) (x : X) {z : ℂ} (hz : z ∈ patch) :
    (areaDensity z).toReal • (‖bel h (m.cover x z)‖^2) = euclidean (m.coeff h x) z := by
  have hz' := patch_small hz
  have nz : 1-‖z‖^2 ≠ 0 := by
    rw [mem_ball,dist_zero_right] at hz'
    exact (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz' (by decide))).ne'
  rw [areaDensity,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,m.harmonic h x z hz',
    euclidean]
  field_simp
  ring

theorem local_mass (h : H) (x : X) (hi : Integrable (fun y => ‖bel h y‖^2) μ) :
    mass (m.coeff h x) = ∫ y in m.cover x '' patch, ‖bel h y‖^2 ∂μ := by
  have hp := m.preserve x
  have hf : AEStronglyMeasurable (fun y => ‖bel h y‖^2)
      (Measure.map (m.cover x) ((volume.restrict patch).withDensity areaDensity)) := by
    rw [hp.map_eq]
    exact hi.aestronglyMeasurable.restrict
  rw [mass_eq (m.hol h x),← hp.map_eq,integral_map hp.measurable.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul area_measurable
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun patch_measurable fun z hz => (m.density h x hz).symm

variable (hnorm : ∀ h, (∫ x, ‖bel h x‖^2 ∂μ) = ‖h‖^2)

include hnorm in
theorem restriction (h : H) (x : X) : mass (m.coeff h x) ≤ ‖h‖^2 := by
  have hi : Integrable (fun y => ‖bel h y‖^2) μ := by
    by_cases e : h = 0
    · apply (integrable_zero X ℝ μ).congr
      filter_upwards with y
      simp [e,m.at_center]
    apply Integrable.of_integral_ne_zero
    rw [hnorm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr e)
  rw [m.local_mass h x hi,← hnorm h]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun y => sq_nonneg _)

include m hnorm in
/-- The pointwise constant in the Beltrami bound. -/
theorem pointwise (h : H) (x : X) : ‖bel h x‖ ≤ 0.55 * ‖h‖ := by
  rw [m.at_center]
  apply le_of_sq_le_sq _ (by positivity)
  have a := (holomorphic_estimate (m.hol h x)).trans (m.restriction hnorm h x)
  linarith only [a,sq_nonneg ‖h‖]

/-- The common Hilbert space densities are supplied only once, by the
coefficient model used in the period derivative. -/
def atlas (M : H →ₗ[ℝ] U →ₗ[ℝ] V) (one : U → X → ℂ)
    (norm : ∀ u, (∫ x, ‖one u x‖^2 ∂μ) = ‖u‖^2)
    (integrable : ∀ u, Integrable (fun x => ‖one u x‖^2) μ)
    (product : ∀ h u, ‖M h u‖^2 = ∫ x, ‖bel h x‖^2 * ‖one u x‖^2 ∂μ)
    (hnorm : ∀ h, (∫ x, ‖bel h x‖^2 ∂μ) = ‖h‖^2) : Atlas M where
  X := X
  μ := μ
  coeff := m.coeff
  hol := m.hol
  restriction := m.restriction hnorm
  density := fun u x => ‖one u x‖^2
  nonneg := fun _ _ => sq_nonneg _
  integrable := integrable
  norm := norm
  product := by
    intro h u
    rw [product]
    simp_rw [m.at_center]

#print axioms preserve
#print axioms local_mass
#print axioms restriction
#print axioms pointwise
#print axioms atlas
end Model
end
end Bolza.PeriodDisk
