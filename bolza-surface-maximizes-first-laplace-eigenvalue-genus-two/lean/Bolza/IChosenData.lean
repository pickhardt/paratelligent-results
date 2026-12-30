import HFinal
import IChartCriterion
import IGreenMetric
import IMotionTransport
import IRiemannData
import IUniformSpectrum

/-! # Identifying the remaining inputs

Metric compatibility at the center, both integration by parts laws,
the symplectic change of basis, the differential charts, and the
four-index identities are now theorems. The remaining deformation
hypothesis compares algebraic models in the same moduli class. -/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 38000

variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {D : ChosenDisks}

structure DeformationLaws (m : HyperbolicData ρ) (D : ChosenDisks) : Prop where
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

structure PeriodSources (m : HyperbolicData ρ) where
  a : PeriodBasis
  k : PoleLaws a.hom
  ex : DeRhamExact a.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann

def PeriodSources.chosen (l : PeriodSources m)
    (s : CentralSpectral (sharedBase (borelDisks D))) (o : OrdinaryDisks D) :
    ChosenPeriods m (borelDisks D) where
  s := l.a.separate
  k := l.k.bilinear l.a.pairing m.density
  t := l.a.primitives
  ex := l.ex
  u := l.u
  H := l.H
  eh := l.eh
  transport := transport_of_pairing l.a.separate m (l.k.bilinear l.a.pairing m.density)
    l.a.primitives l.eh l.a.paired
  curve := o.charts s.meas

def SharedMetric.atlas (d : SharedMetric D ρ) (s : CentralSpectral (sharedBase D))
    (a : DeformationLaws (d.data s) D) : AtlasLaws (d.data s) D where
  cover := d.cover s
  calculus x := calculus_of_charts ((familyOn D) x).centered ((familyOn D) x).charts
  representative := a.representative

def SpectralLaws (D : ChosenDisks) :=
  ∀ x, 3.838886 ≤ gapOf (familyOn D) x → Crossing.DiskSpectrum ((familyOn D) x)

def ChosenPeriods.spectral (l : ChosenPeriods m D) (b : SpectralLaws D) :
    l.FourPointData := fun x h => (b x h).four (l.geometry.curve x h)

#print axioms PeriodSources.chosen
#print axioms SharedMetric.atlas
#print axioms ChosenPeriods.spectral
end
end Bolza.Geo
