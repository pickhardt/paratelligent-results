import CNAverage

/-! # Cylinder integration and finite multiplicity
Both sheets of the normal parameterization are represented by a single
interval of mass one. The area element is 2 ℓ cosh(r) dr dt. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Fermi
variable {ell : ℝ}
def jac (ell r : ℝ) := 2 * ell * cosh r

def density (ell : ℝ) (z : ℝ × ℝ) := ENNReal.ofReal (jac ell z.1)

def cylinder (ell : ℝ) := (radial.prod angular).withDensity (density ell)

theorem integrate (e : 0 < ell) {f : ℝ × ℝ → ℝ} (h : Control f) :
    (∫ z, f z ∂cylinder ell) =
      2 * ell * (∫ r in (0:ℝ)..R, average f r * cosh r) := by
  have q : Continuous (jac ell) := by unfold jac; fun_prop
  have m : Measurable (density ell) :=
    (q.measurable.comp measurable_fst).ennreal_ofReal
  have d (z : ℝ × ℝ) : (density ell z).toReal = jac ell z.1 :=
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (cosh_pos _).le)
  have b : Integrable (fun z => jac ell z.1 * f z) (radial.prod angular) := by
    obtain ⟨B,g⟩ := h.bound
    obtain ⟨M,a⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn q.continuousOn
    refine (integrable_const (M*B)).mono'
      ((q.measurable.comp measurable_fst).mul h.meas).aestronglyMeasurable ?_
    have u : ∀ᵐ z ∂radial.prod angular, z.1 ∈ Ioc (0:ℝ) R :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [u] with z hz
    have k := a z.1 (Ioc_subset_Icc_self hz)
    rw [norm_mul]
    exact mul_le_mul k (g z) (norm_nonneg _) ((norm_nonneg _).trans k)
  rw [cylinder,integral_withDensity_eq_integral_toReal_smul m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp_rw [d,smul_eq_mul]
  rw [integral_prod _ b,intervalIntegral.integral_of_le (by norm_num [R] : 0 ≤ R),
    ← integral_const_mul]
  change (∫ r, ∫ t, jac ell r * f (r,t) ∂angular ∂radial) = _
  apply integral_congr_ae
  filter_upwards with r
  rw [integral_const_mul,average,jac]
  ring

variable {X : Type} [MeasurableSpace X] {n : ℕ}
open scoped Classical
def active (s : Set (X × Fin n)) (x : X) := Finset.univ.filter (fun i => (x,i) ∈ s)
def total (s : Set (X × Fin n)) (f : X × Fin n → ℝ) (x : X) :=
  ∑ i ∈ active s x, f (x,i)

omit [MeasurableSpace X] in
theorem total_eq (s : Set (X × Fin n)) (f : X × Fin n → ℝ) (x : X) :
    total s f x = ∑ i, s.indicator f (x,i) := by
  simp [total,active,Finset.sum_filter,Set.indicator]

theorem total_control {s : Set (X × Fin n)} (m : MeasurableSet s)
    {f : X × Fin n → ℝ} (h : Control f) : Control (total s f) := by
  have c := h.cut m
  obtain ⟨B,b⟩ := c.bound
  simp_rw [show total s f = _ from funext (total_eq s f)]
  refine ⟨Finset.measurable_sum _ fun i _ => c.meas.comp measurable_prodMk_right,
    (n:ℝ)*B,fun x => ?_⟩
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
    (fun i => ‖s.indicator f (x,i)‖) B (fun i _ => b (x,i)))

theorem transport {s : Set (X × Fin n)} {μ : Measure X} [IsFiniteMeasure μ]
    {φ : ℝ × ℝ → X × Fin n} (e : 0 < ell) (m : MeasurableSet s)
    (p : MeasurePreserving φ (cylinder ell) ((μ.prod Measure.count).restrict s))
    {f : X × Fin n → ℝ} (h : Control f) :
    (∫ x, total s f x ∂μ) =
      2 * ell * (∫ r in (0:ℝ)..R, average (f ∘ φ) r * cosh r) := by
  rw [← integrate e (h.comp p.measurable)]
  change _ = ∫ z, f (φ z) ∂cylinder ell
  rw [← integral_map p.measurable.aemeasurable h.meas.aestronglyMeasurable,
    p.map_eq,← integral_indicator m,integral_prod _ ((h.cut m).integrable _)]
  simp_rw [integral_count,total_eq]

end Fermi
end
end Klein.Sys
