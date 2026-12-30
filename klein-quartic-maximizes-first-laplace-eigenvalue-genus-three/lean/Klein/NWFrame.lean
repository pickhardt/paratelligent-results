import NPCovariance
import NTMarked
/-! Under a transition of orthonormal frames the axial derivative
is multiplied by the conformal density. The two factors cancel
the area Jacobian in the Beltrami pairing. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

structure Axial where
  c : ℝ
  s : ℝ
  sign : ℝ
  unit : c^2 + s^2 = 1
  orientation : sign^2 = 1

namespace Axial
variable (B : Axial)

def x (ρ : ℝ) (a b : ℂ) := ρ * (B.c * a + B.s * b)
def y (ρ : ℝ) (a b : ℂ) := ρ * B.sign * (B.c * b - B.s * a)

def field (t : ℝ) :=
  ((B.c:ℂ) + Complex.I * B.s)^2 * (B.sign * Complex.I * t / 2)

theorem contraction (ρ t : ℝ) (a b c d : ℂ) :
    (ρ ^ 2) • ComplexTest.polar (B.field t) a b c d =
      -((t:ℂ) * (B.x ρ a b * conj (B.y ρ c d) + B.y ρ a b * conj (B.x ρ c d))) := by
  simp [ComplexTest.polar, x, y, field, Complex.real_smul, pow_two]
  ring

#print axioms contraction

end Axial

open Set ComplexTest
variable {S : Type} [MeasurableSpace S] {μ : Measure S} {g : ℝ}

def rectangle (w : Gallery.Collar g) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 w.L)).prod (volume.restrict (Ioc 0 w.R))

def jac (w : Gallery.Collar g) (p : ℝ × ℝ) := ENNReal.ofReal (w.density p.2 ^ 2)

/-- The half-open ranges cut the longitudinal circle at a single point.
The coordinate measure has the conformal area density. -/
structure Strip (μ : Measure S) (w : Gallery.Collar g) where
  region : Set S
  measurable : MeasurableSet region
  coord : S → ℝ × ℝ
  chart : ℝ × ℝ → S
  inverse : ∀ᵐ x ∂μ.restrict region, chart (coord x) = x
  regular : AEMeasurable coord (μ.restrict region)
  density : Measurable w.density
  area : Measure.map coord (μ.restrict region) = (rectangle w).withDensity (jac w)

namespace Strip
variable {w : Gallery.Collar g} (u : Strip μ w)

theorem pullback (F : S → ℂ) (P : ℝ × ℝ → ℂ) (h : Integrable P (rectangle w))
    (e : ∀ᵐ p ∂rectangle w, (w.density p.2 ^ 2) • F (u.chart p) = P p) :
    IntegrableOn F u.region μ ∧ (∫ x in u.region, F x ∂μ) = ∫ p, P p ∂rectangle w := by
  let f := F ∘ u.chart
  have meas : Measurable (jac w) :=
    ((u.density.comp measurable_snd).pow_const 2).ennreal_ofReal
  have lt : ∀ᵐ p ∂rectangle w, jac w p < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq : (fun p => (jac w p).toReal • f p) =ᵐ[rectangle w] P := by
    simpa only [jac,f,Function.comp_apply,ENNReal.toReal_ofReal (sq_nonneg _)] using e
  have hf : Integrable f (Measure.map u.coord (μ.restrict u.region)) := by
    rw [u.area,integrable_withDensity_iff_integrable_smul' meas lt]
    exact h.congr eq.symm
  have he : f ∘ u.coord =ᵐ[μ.restrict u.region] F := by
    filter_upwards [u.inverse] with x hx
    exact congrArg F hx
  refine ⟨(hf.comp_aemeasurable u.regular).congr he,(integral_congr_ae he.symm).trans ?_⟩
  refine (integral_map u.regular hf.aestronglyMeasurable).symm.trans ?_
  rw [u.area,integral_withDensity_eq_integral_toReal_smul meas lt]
  exact integral_congr_ae eq

#print axioms pullback
end Strip
end
end Klein.Stability.Tiles.Triangulation
