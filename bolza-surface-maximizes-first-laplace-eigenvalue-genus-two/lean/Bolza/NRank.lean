import NRadial

/-! # A weak rank estimate with smooth test functions

The scalar functions available on the algebraic surface are smooth.
A difference of two radial bumps admits a smooth compactly supported
primitive, so that the weak estimate needs only these test functions.
-/
namespace Bolza.WeakRank
open MeasureTheory Set Filter Complex Poincare Lowering
open scoped ComplexConjugate
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 27000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
   {p : ℂ → X} {S : Set X} {θ : ℂ → ℂ}

variable {u : Lp ℂ 2 (vol ν)}

def SuppliesSmooth (d : DiskTests (vol ν)) (p : ℂ → X) (S : Set X) (θ : ℂ → ℂ) : Prop :=
  ∀ ψ : ℂ → ℂ, (∀ z, ContDiffAt ℝ ∞ ψ z) → (∀ z, 0.636 < ‖z‖ → ψ z = 0) →
    ∃ t : d.tests, (∀ z ∈ patch, raised (d.chart t (p z)) = θ z * D I ψ z) ∧
      ∀ y ∉ S, raised (d.chart t y) = 0

theorem planar_smooth (hp : ReadsArea ν p S) {d : DiskTests (vol ν)}
    (tests : SuppliesSmooth d p S θ)
    (hu : u ∈ d.toLowering.harmonic) (turn : (-I) • u ∈ d.toLowering.harmonic)
    (ψ : ℂ → ℂ) (sm : ∀ z, ContDiffAt ℝ ∞ ψ z) (supp : ∀ z, 0.636 < ‖z‖ → ψ z = 0) :
    (∫ z, D I ψ z * coefficient p θ u z) = 0 := by
  obtain ⟨t,local_eq,out⟩ := tests ψ sm supp
  obtain ⟨i,h⟩ := test_zero d hu turn t
  have e := (read hp i).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [out y hy,zero_mul]),
    h] at e
  apply Eq.trans _ e
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ patch
  · rw [coefficient,indicator_of_mem hz,indicator_of_mem hz,local_eq z hz,
      Complex.real_smul,Complex.real_smul]
    ring
  · rw [zero_out _ hz,mul_zero,indicator_of_not_mem hz]

#print axioms planar_smooth
end
end Bolza.WeakRank

namespace Bolza.WeakRank
open MeasureTheory Poincare Topology Filter
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27000

variable {H : ℂ → ℂ} (h : Integrable H)

include h


omit h in
theorem smooth_weight : ContDiff ℝ ∞ g :=
  cutoff.contDiff.mul ((contDiff_const.sub contDiff_id).pow 2)

private theorem dilated (a : ℂ) {δ : ℝ} (p : 0 < δ) :
    Integrable (fun z : ℂ => ((g (‖z-a‖^2 / δ) / δ : ℝ) : ℂ) * H z) := by
  have c : Continuous (fun z : ℂ => ((g (‖z-a‖^2 / δ) / δ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((smooth.continuous.comp
      (((continuous_id.sub continuous_const).norm.pow 2).div_const δ)).div_const δ)
  apply h.bdd_mul c.aestronglyMeasurable
  refine ⟨1 / δ,fun z => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pos _) p.le)]
  exact div_le_div_of_nonneg_right (bound _) p.le

theorem ae_smooth_identity (weak : ∀ ψ : ℂ → ℂ, (∀ z, ContDiffAt ℝ ∞ ψ z) →
    (∀ z, 0.636 < ‖z‖ → ψ z = 0) → (∫ z, D Complex.I ψ z * H z) = 0) :
    ∀ᵐ a ∂volume, ‖a‖ < 0.001 → (∫ z : ℂ, (g (‖z-a‖^2) : ℂ) * H z) =
      ((∫ z : ℂ, g (‖z‖^2) : ℝ) : ℂ) * H a := by
  filter_upwards [ae_radial h smooth pos bound cut] with a t
  intro ha
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds t ?_
  filter_upwards [self_mem_nhdsWithin, Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num) |>
    mem_nhdsWithin_of_mem_nhds] with δ hp hd
  change 0 < δ at hp
  change δ < 1 at hd
  obtain ⟨ψ,m,s,d⟩ := smooth_primitive smooth_weight hole cut hp hd ha
  have eq := weak ψ m s
  simp only [d,Complex.ofReal_sub,sub_mul] at eq
  exact sub_eq_zero.mp ((integral_sub (weighted h a) (dilated h a hp)).symm.trans eq)

#print axioms ae_smooth_identity
end
end Bolza.WeakRank

namespace Bolza.WeakRank
open MeasureTheory Filter Metric Poincare
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3150000
set_option maxRecDepth 27000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {p : ℂ → X} {S : Set X}
    {H : ℂ → ℂ} {u : Lp ℂ 2 (vol ν)}

theorem local_smooth_estimate (hp : ReadsArea ν p S) (ih : Integrable H)
    (magnitude : ∀ z ∈ patch, ‖H z‖ = density z * ‖u (p z)‖)
    (vanish : ∀ z ∉ patch, H z = 0)
    (weak : ∀ ψ : ℂ → ℂ, (∀ z, ContDiffAt ℝ ∞ ψ z) →
      (∀ z, 0.636 < ‖z‖ → ψ z = 0) → (∫ z, D Complex.I ψ z * H z) = 0) :
    ∀ᵐ a : ℂ, ‖a‖ < 0.001 → ‖u (p a)‖^2 ≤ constant * ‖u‖^2 := by
  obtain ⟨ie,le⟩ := estimate hp u
  filter_upwards [ae_smooth_identity ih weak] with a ha
  intro small
  have hm := mass_lower
  have mp : 0 ≤ mass := (by positivity : (0:ℝ) ≤ 0.255 * Real.pi).trans hm
  apply dual (weight_integrable a) ie (weighted ih a) (norm_nonneg _) hm (mass_shift a) le
  · rw [ha small,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ ∫ z : ℂ, g (‖z‖^2) from mp),
      magnitude a (near_patch small)]
    rw [mul_comm 4,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (density_four (near_patch small)) (norm_nonneg _)) mp
  · intro z
    by_cases hz : z ∈ patch
    · rw [energy,Set.indicator_of_mem hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pos _),magnitude _ hz]
      exact cost (pos _) (density_pos hz).le (density_shift small hz)
    · rw [energy,Set.indicator_of_not_mem hz,vanish z hz,mul_zero,norm_zero,mul_zero,zero_add]
      exact mul_nonneg (by positivity) (pos _)

#print axioms local_smooth_estimate
end
end Bolza.WeakRank

namespace Bolza.WeakRank
open MeasureTheory Filter Topology Metric Set Lowering
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 27000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure (vol ν)]
    {d : DiskTests (vol ν)}

theorem local_smooth_bound {p : ℂ → X} {θ : ℂ → ℂ}
    (hp : ReadsArea ν p (p '' patch)) (meas : Measurable (patch.indicator θ))
    (unit : ∀ z ∈ patch, ‖θ z‖ = 1) (test : SuppliesSmooth d p (p '' patch) θ)
    {u : Lp ℂ 2 (vol ν)} (hu : u ∈ d.toLowering.harmonic)
    (hi : (-Complex.I) • u ∈ d.toLowering.harmonic) :
    ∀ᵐ z : ℂ, ‖z‖ < 0.001 → ‖u (p z)‖^2 ≤ constant * ‖u‖^2 :=
  local_smooth_estimate hp (coeff_int (u:=u) hp meas unit) (mag unit) zero_out
    (planar_smooth hp test hu hi)

theorem rank_of_smooth_disks [TopologicalSpace X] [CompactSpace X] [IsProbabilityMeasure ν]
    {p : X → ℂ → X} (op : ∀ x, ∃ e : PartialHomeomorph ℂ X, 0 ∈ e.source ∧ ⇑e = p x)
    (center : ∀ x, p x 0 = x)
    (area : ∀ x s, MeasurableSet s → s ⊆ ball (0:ℂ) 1 → InjOn (p x) s →
      ν (p x '' s) = ∫⁻ z in s, probability z)
    (inj : ∀ x, InjOn (p x) patch)
    (preserve : ∀ x, ReadsArea ν (p x) (p x '' patch))
    (θ : X → ℂ → ℂ) (meas : ∀ x, Measurable (patch.indicator (θ x)))
    (unit : ∀ x z, z ∈ patch → ‖θ x z‖ = 1)
    (turn : ∀ u ∈ d.toLowering.harmonic, (-Complex.I) • u ∈ d.toLowering.harmonic)
    (test : ∀ x, SuppliesSmooth d (p x) (p x '' patch) (θ x)) :
    Module.rank ℝ d.toLowering.harmonic ≤ 6 := by
  apply upper _ turn (C:=constant)
  · intro u hu
    exact global_ae (w:=probability) op center area inj (P:=fun y => ‖u y‖^2 ≤ constant * ‖u‖^2)
      (fun x => local_smooth_bound (preserve x) (meas x) (unit x) (test x) hu (turn u hu))
  · have mass_total : (vol ν).real univ = 4 * Real.pi := by
      simp [vol,Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.pi)]
    rw [mass_total]
    exact strict

#print axioms rank_of_smooth_disks
end
end Bolza.WeakRank

