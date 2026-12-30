import RealQuadraticSpan

/-! Pullback in the disk coordinate. Each monic form has coefficient
2 f dz, so its unit-frame expression is (1−|z|²) f up to a common
phase. A quadratic product therefore has coefficient 4 fᵢ fⱼ dz². -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts Metric Set
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 900000

structure MonicDisks (ρ : Point → ℝ) where
  cover : Point → ℂ → Point
  center : ∀ x, cover x 0 = x
  meas : ∀ x, Measurable (cover x)
  systole : PeriodDisk.BolzaSystole cover
  area : ∀ x s, MeasurableSet s → s ⊆ ball (0:ℂ) 1 → InjOn (cover x) s →
    SheetArea.measure ρ (cover x '' s) = ∫⁻ z in s, PeriodDisk.areaDensity z
  φ : Point → ℂ → ℂ
  unit : ∀ x z, z ∈ ball (0:ℂ) 1 → ‖φ x z‖ = 1
  f : Fin 2 → Point → ℂ → ℂ
  hol : ∀ i x, DifferentiableOn ℂ (f i x) (ball 0 1)
  frame : ∀ i x z, z ∈ ball (0:ℂ) 1 →
    φ x z * rawOmega ρ i (cover x z) = ((1-‖z‖^2 : ℝ) : ℂ) * f i x z

namespace MonicDisks
variable {ρ : Point → ℝ} (d : MonicDisks ρ) (a : ProductMetric ρ)

def combine : (Fin 3 → ℂ) →ₗ[ℂ] Point → ℂ → ℂ where
  toFun c x z := c 0 * (d.f 0 x z * d.f 0 x z) +
    c 1 * (d.f 0 x z * d.f 1 x z) + c 2 * (d.f 1 x z * d.f 1 x z)
  map_add' c e := by funext x z; simp only [Pi.add_apply]; ring
  map_smul' u c := by
    funext x z
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem combine_hol (c : Fin 3 → ℂ) (x : Point) :
    DifferentiableOn ℂ (d.combine c x) (ball 0 1) := by
  have p := d.hol 0 x
  have q := d.hol 1 x
  exact (((differentiableOn_const (c 0)).mul (p.mul p)).add
    ((differentiableOn_const (c 1)).mul (p.mul q))).add ((differentiableOn_const (c 2)).mul (q.mul q))

def coeff : a.Q →ₗ[ℝ] Point → ℂ → ℂ :=
  (d.combine.comp a.basis.symm.toLinearMap).restrictScalars ℝ

theorem phase (c : Fin 3 → ℂ) (x : Point) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    d.φ x z ^ 2 * ProductMetric.evaluate ρ (d.cover x z) c =
      ((1-‖z‖^2 : ℝ) : ℂ)^2 * d.combine c x z := by
  let S := ((1-‖z‖^2 : ℝ) : ℂ)
  let F := fun i => rawOmega ρ i (d.cover x z)
  have pair (i j : Fin 2) : d.φ x z ^ 2 * (F i * F j) = S^2 * (d.f i x z * d.f j x z) := by
    rw [sq,sq,mul_mul_mul_comm (d.φ x z) _ (F i),mul_mul_mul_comm S S]
    rw [show d.φ x z * F i = S * d.f i x z from d.frame i x z hz,
        show d.φ x z * F j = S * d.f j x z from d.frame j x z hz]
  change d.φ x z ^ 2 * (c 0 * (F 0 * F 0) + c 1 * (F 0 * F 1) + c 2 * (F 1 * F 1)) =
    S^2 * (c 0 * (d.f 0 x z * d.f 0 x z) + c 1 * (d.f 0 x z * d.f 1 x z) +
      c 2 * (d.f 1 x z * d.f 1 x z))
  linear_combination c 0 * pair 0 0 + c 1 * pair 0 1 + c 2 * pair 1 1

theorem harmonic (h : a.Q) (x : Point) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    ‖a.quadratic.bel h (d.cover x z)‖ = (1-‖z‖^2)^2 * ‖d.coeff a h x z‖ := by
  have e := congrArg norm (d.phase (a.basis.symm h) x z hz)
  rw [norm_mul,norm_pow,d.unit _ _ hz,one_pow,one_mul,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
  exact (Complex.norm_conj (a.value (d.cover x z) h)).trans e

def model : PeriodDisk.Model (SheetArea.measure ρ) a.quadratic.bel where
  cover := d.cover
  center := d.center
  meas := d.meas
  systole := d.systole
  area := d.area
  coeff := d.coeff a
  hol h x := d.combine_hol (a.basis.symm h) x
  harmonic := d.harmonic a

#print axioms model
end MonicDisks
end
end Bolza.Geo
