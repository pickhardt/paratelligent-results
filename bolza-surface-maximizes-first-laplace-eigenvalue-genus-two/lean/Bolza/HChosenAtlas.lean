import HGlobal
import HChosen

/-! # Comparison on the selected genus-two models

The representatives, identification at the center and normalization of
the two elementary differentials have all been fixed by construction.
The assumptions still concern the covering disks, analytic and topological
laws and the two spectral contractions for the resulting frame.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 780000
set_option maxRecDepth 32000

variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {D : ChosenDisks}

structure AtlasLaws (m : HyperbolicData ρ) (D : ChosenDisks) where
  cover : ∀ x z, z ∈ ball (0:ℂ) Bolza.diskRadius →
    Quintic.basePoint ((centralId D) (((familyOn D) Quintic.base.moduli).cover x z)) =
      m.disks.cover (Quintic.basePoint ((centralId D) x)) z
  calculus : ∀ x, Quasi.Surface.Calculus ((familyOn D) x).ν ((familyOn D) x).cover
  representative : ∀ x (P : Quintic), P.moduli = x →
    ∃ η : P.Curve ≃ₜ ((familyOn D) x).Y.Curve,
      (∀ y : P.Curve, y ≠ none → P.f (P.xCoord y) ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧
        HasDerivAt (fun z => P.xCoord (η.symm (Tube.scaled ((familyOn D) x).cover (η y) z))) t 0) ∧
      ∀ (φ : Quintic.base.Curve ≃ₜ P.Curve) (v : m.density.product.Q),
        (∀ z, ‖m.density.product.quadratic.bel v z‖ < 1) →
        Realizes ρ (m.density.product.quadratic.bel v) P φ →
        let r := transported (((centralId D).trans φ).trans η) ((familyOn D) x).cover
        Nonempty (SmoothCharts ((familyOn D) Quintic.base.moduli).cover r) ∧
        Nonempty (CurvatureLaws ((familyOn D) Quintic.base.moduli).centered r)

def AtlasLaws.atlases (a : AtlasLaws m D) : UniformAtlases m (familyOn D) :=
  ⟨centralId D,a.cover,a.calculus,a.representative⟩

#print axioms AtlasLaws.atlases
end
end Bolza.Geo
