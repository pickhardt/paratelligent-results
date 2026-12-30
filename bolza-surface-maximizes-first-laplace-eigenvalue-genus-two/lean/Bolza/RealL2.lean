import RealL2Base
import GeoDiskModel

/-!
Realize the Beltrami action on L². The centered-disk bound places the
product in L², so the multiplication operator is defined without a
separate bounded-multiplier hypothesis. The conjugation is required
because the codomain is represented in the conjugate frame.
-/
namespace Bolza.Geo.RealL2
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

variable {T H : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : H →ₗ[ℝ] T → ℂ) (m : PeriodDisk.Model μ b)
    (hn : ∀ h, (∫ t, ‖b h t‖^2 ∂μ) = ‖h‖^2)
    (meas : ∀ h, AEStronglyMeasurable (b h) μ)

include m hn meas in
theorem memLp (h : H) (u : U μ) :
    MemLp (fun t => conj (b h t * u t)) 2 μ := by
  apply (Lp.memLp u).of_le_mul (c := 0.55 * ‖h‖)
  · exact Complex.continuous_conj.comp_aestronglyMeasurable
      ((meas h).mul (Lp.aestronglyMeasurable u))
  · filter_upwards with t
    rw [Complex.norm_conj, norm_mul]
    exact mul_le_mul_of_nonneg_right (m.pointwise hn h t) (norm_nonneg _)

def act (h : H) (u : U μ) : U μ :=
  (memLp b m hn meas h u).toLp _

theorem act_apply (h : H) (u : U μ) :
    ∀ᵐ t ∂μ, act b m hn meas h u t = conj (b h t * u t) :=
  (memLp b m hn meas h u).coeFn_toLp

def M : H →ₗ[ℝ] U μ →ₗ[ℝ] U μ where
  toFun h :=
    { toFun := act b m hn meas h
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [act_apply b m hn meas h (u+v), Lp.coeFn_add u v,
          Lp.coeFn_add (act b m hn meas h u) (act b m hn meas h v),
          act_apply b m hn meas h u, act_apply b m hn meas h v] with t ha he hs hu hv
        simp only [ha, he, hs, Pi.add_apply, hu, hv, mul_add, map_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [act_apply b m hn meas h (c • u), Lp.coeFn_smul c u,
          Lp.coeFn_smul c (act b m hn meas h u), act_apply b m hn meas h u]
          with t ha he hs hu
        simp only [RingHom.id_apply, ha, he, hs, Pi.smul_apply, hu, Complex.real_smul,
          map_mul, Complex.conj_ofReal]
        ring }
  map_add' h k := by
    ext1 u
    change act b m hn meas (h+k) u = act b m hn meas h u + act b m hn meas k u
    apply Lp.ext
    filter_upwards [act_apply b m hn meas (h+k) u,
      Lp.coeFn_add (act b m hn meas h u) (act b m hn meas k u),
      act_apply b m hn meas h u, act_apply b m hn meas k u] with t ha hs hh hk
    simp only [ha, hs, Pi.add_apply, hh, hk, map_add, add_mul]
  map_smul' c h := by
    ext1 u
    change act b m hn meas (c • h) u = c • act b m hn meas h u
    apply Lp.ext
    filter_upwards [act_apply b m hn meas (c • h) u,
      Lp.coeFn_smul c (act b m hn meas h u), act_apply b m hn meas h u] with t ha hs hh
    simp only [ha, hs, Pi.smul_apply, hh, map_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    ring

def coeffs : GeoProducts.Coeffs μ (M b m hn meas) where
  one u t := u t
  bel := b
  metric := metric
  zero := zero
  hnorm := hn
  multiply h u := by
    change ∀ᵐ t ∂μ, conj (act b m hn meas h u t) = b h t * u t
    filter_upwards [act_apply b m hn meas h u] with t ht
    rw [ht, Complex.conj_conj]

#print axioms memLp
#print axioms M
#print axioms coeffs
end
end Bolza.Geo.RealL2
