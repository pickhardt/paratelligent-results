import SixteenFamily
import SixteenLocal
import SixteenEven
import SixteenRayleigh

/-! # Change of variables on an immersed cylinder

The measure on the surface is area divided by 4π. The parameter θ consists
of a choice of side and normalized arclength on the core. The last coordinate
is distance divided by R. The measure on θ has mass one, so both sides of
the core together contribute the factor 2ℓR/(4π).

The area law is the ordinary change of variables with multiplicity. Its
test functions may depend on the point, distance, and unit normal.
The Poincaré inequality is stated for all C¹ functions on the surface.
-/
namespace Bolza.Tube
open Set MeasureTheory Real
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

abbrev Param := Bool × Set.Icc (0:ℝ) 1
abbrev Domain := Param × Set.Icc (0:ℝ) 1
variable {X : Type} [MeasurableSpace X]

structure Cylinder (ν : Measure X) (d ℓ : ℝ) where
  pos : 0 < ℓ
  chart : X → ℂ → X
  center : ∀ x, chart x 0 = x
  l : X → List Sheet
  lifts : LocalSheets chart l
  p : Param → ℝ → X
  v : Param → ℝ → ℂ
  paths : ∀ θ, PathLaw chart (p θ) (v θ)
  smooth : SmoothFamily chart p
  μ : Measure Param
  prob : IsProbabilityMeasure μ
  area : ∀ H : X → ℝ → ℂ → ℝ,
    Continuous (fun w : Domain => H (p w.1 w.2) w.2 (v w.1 w.2)) →
    Integrable (traceSheets l H) ν ∧
    (∫ y, traceSheets l H y ∂ν) =
      ℓ * R / (2*π) * ∫ θ, (∫ t in (0:ℝ)..1, H (p θ t) t (v θ t) * weight t) ∂μ
  poincare : ∀ F G, COne chart F G →
    d * ((∫ y, (F y)^2 ∂ν) - (∫ y, F y ∂ν)^2) ≤ ∫ y, ‖G y‖^2 ∂ν

namespace Cylinder
variable {ν : Measure X} {d ℓ ξ : ℝ} (c : Cylinder ν d ℓ) (e : Eigenmode ξ)

def F := push c.l e.profile
def G := gradient c.l e.profile

theorem regular : COne c.chart (c.F e) (c.G e) :=
  c.lifts.cOne ⟨e.profile_C1, e.profile_even, fun t ht => e.profile_zero t ht.le⟩

theorem cont_last : Continuous (fun w : Domain => (w.2 : ℝ)) :=
  continuous_subtype_val.comp continuous_snd

theorem mass :
    Integrable (c.F e) ν ∧ (∫ y, c.F e y ∂ν) = ℓ * e.a * sinh R / (2*π) := by
  letI := c.prob
  have m := c.area (fun _ t _ => e.profile t) (e.profile_C1.continuous.comp cont_last)
  refine ⟨m.1,m.2.trans ?_⟩
  have he : (∫ t in (0:ℝ)..1, e.profile t * weight t) =
      (∫ t in (0:ℝ)..1, e.f t * weight t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [e.profile_val t (by rwa [uIcc_of_le zero_le_one] at ht)]
  simp only [he, integral_const, measureReal_univ_eq_one, one_smul]
  rw [show ℓ * R / (2*π) * (∫ t in (0:ℝ)..1, e.f t * weight t) =
    ℓ / (2*π) * (R * ∫ t in (0:ℝ)..1, e.f t * weight t) by ring, e.f_mean]
  ring

/-- Neumann integration by parts on one normal path. Both derivatives
carry a scale factor because the normal coordinate ranges from 0 to 1. -/
theorem along (θ : Param) :
    (∫ t in (0:ℝ)..1, (deriv e.profile t / R) *
      ⟪c.v θ t, c.G e (c.p θ t)⟫_ℝ * weight t) =
    ξ * (∫ t in (0:ℝ)..1, (e.profile t - e.a) * c.F e (c.p θ t) * weight t) := by
  have h := (c.paths θ).chain (c.regular e)
  have w := e.weak _ _ h.1 h.2
  have hr : R ≠ 0 := by norm_num [R]
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (w.trans (congrArg (fun a : ℝ => R^2 * ξ * a) ?_))
  · apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [e.profile_deriv t (by rwa [uIcc_of_le zero_le_one] at ht)]
    have hw := (weight_pos t).ne'
    field_simp
    ring
  · apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [e.profile_val t (by rwa [uIcc_of_le zero_le_one] at ht)]

end Cylinder
end
end Bolza.Tube
