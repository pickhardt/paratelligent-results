import NWolpert
import NModel
import NSystole
import NClosed
import NTensorLaw
import NCurvature
import NSpectrum
import NGauss

/-! # The comparison with the geometry of the quartic constructed
The data of the deformations of the quartic are constructed here. Their 21
coverings, six quadratic differentials, 336 symmetries, traces and crossing
matrix are constructed from the uniformization of the quartic. Its systole is
proved in `NSystole`. Its first eigenvalue is that of the hyperbolic plane modulo its group. -/
namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison KleinMap
open Stability.Tiles.Triangulation.Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000

/-- The first eigenvalue of the hyperbolic plane modulo the group of the quartic: the
infimum of the Rayleigh quotient over locally Lipschitz functions of mean zero. -/
def quotientFirst : ℝ := Order.quartic_closed.first Order.translations

theorem quotient_first (a : Surface (Glued reference)) : quotientFirst = a.calculus.eigenvalue :=
  Order.glued_first.symm.trans a.calculus.equality.symm

/-- Textbook facts on the spectrum of the quartic. The curve is uniformized by the group
of `Order.quartic`, and it has a basis of smooth eigenfunctions, whose first positive
eigenvalue is the infimum `quotientFirst`. Its primitive closed geodesics are listed, and
Selberg's trace formula holds. The bounds on the low eigenvalues and their multiplicities
are proved from these in `NSpectrum`. The other fields are a Sobolev inequality and one
more derivative of the eigenfunctions. The divergence theorem on a triangle is proved in `NGauss`. Bochner's formula is proved from these in `NCurvature`. -/
structure QuarticSpectrum where
  uniformization : Stability.Tiles.Triangulation.UpperUniformization
  levels : Quartic.Levels uniformization
  first : levels.eigen 1 = quotientFirst
  l : ℕ → ℝ
  geodesics : Fuchs.Geodesics Order.quartic l
  selberg : StandardTrace (fun i => levels.eigen (i+1)) l
  estimate : Stability.Tiles.Triangulation.Standard.Broken.SobolevBound
  third : ∀ n, ContDiffOn ℝ 3 (Stability.Tiles.Triangulation.Standard.Broken.diskRead uniformization (levels.f n)) (_root_.Metric.ball (0:ℂ) 1)

/-- The divergence theorem on a triangle. -/
theorem QuarticSpectrum.gauss (_ : QuarticSpectrum) : Stability.Tiles.Triangulation.Standard.Broken.ChamberGauss :=
  Klein.Gauss.chamberGauss

/-- The spectrum with its bounds. -/
def QuarticSpectrum.modes (s : QuarticSpectrum) :
    Stability.Tiles.Triangulation.Standard.Broken.Spectrum s.uniformization quotientFirst :=
  s.levels.spectrum s.geodesics s.first s.gauss s.selberg

def assemble {K : Type} [MetricSpace K] (a : Calculus K) {g : ℝ} (e : g = a.eigenvalue)
    (u : Stability.Tiles.Triangulation.UpperUniformization) (m : Stability.Tiles.Triangulation.Standard.Broken.Spectrum u g)
    (b : Stability.Tiles.Triangulation.Standard.Broken.ChamberGauss) (c : Stability.Tiles.Triangulation.Standard.Broken.SobolevBound)
    (w : m.GradientLaw) : Reference a := by
  subst e; exact ⟨u,m,b,c,w⟩

/-- The spectrum of the quotient is that of the glued model. -/
def QuarticSpectrum.reference (s : QuarticSpectrum) (a : Surface (Glued reference)) : Reference a.calculus :=
  assemble a.calculus (quotient_first a) s.uniformization s.modes s.gauss s.estimate (Stokes.gradient_law s.modes s.gauss s.third)

theorem assemble_third {K : Type} [MetricSpace K] (a : Calculus K) {g : ℝ} (e : g = a.eigenvalue)
    (u : Stability.Tiles.Triangulation.UpperUniformization) (m : Stability.Tiles.Triangulation.Standard.Broken.Spectrum u g)
    (b : Stability.Tiles.Triangulation.Standard.Broken.ChamberGauss) (c : Stability.Tiles.Triangulation.Standard.Broken.SobolevBound)
    (w : m.GradientLaw)
    (third : ∀ n, ContDiffOn ℝ 3 (Stability.Tiles.Triangulation.Standard.Broken.diskRead u (m.f n)) (_root_.Metric.ball (0:ℂ) 1)) :
    Stokes.ThirdOrder (assemble a e u m b c w).scalar := by
  subst e; intro n; exact third n

/-- The analysis of vector fields on the quartic, from Weyl's lemma. -/
def quarticFoundation (s : QuarticSpectrum) (a : Surface (Glued reference)) (w : Stokes.WeylLemma (s.reference a).scalar) :
    WeakJet.Foundation (s.reference a).scalar :=
  have t : Stokes.ThirdOrder (s.reference a).scalar :=
    assemble_third a.calculus (quotient_first a) s.uniformization s.modes s.gauss s.estimate (Stokes.gradient_law s.modes s.gauss s.third) s.third
  Stokes.Regularity.foundation ⟨t,w⟩

/-- The reference data still assumed. `weyl` is Weyl's lemma. `deformed` contains only the solutions of
two elliptic equations, Wolpert's formula at one crossing and uniformization. -/
structure QuarticModel (a : Surface (Glued reference)) where
  scalar : QuarticSpectrum
  weyl : Stokes.WeylLemma (scalar.reference a).scalar
  coordinates : LocalCoordinates Parameter
  deformed : ∀ h, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 →
    Nonempty (Core.Cylinder.QuarticDeformation reference_data (scalar.reference a).scalar ‖h‖ (coordinates.P h))

def QuarticModel.model {a : Surface (Glued reference)} (k : QuarticModel a) : Model a :=
  ⟨klein_systole,k.scalar.reference a,quarticFoundation k.scalar a k.weyl,k.coordinates,fun h lo hi =>
    (k.deformed h lo hi).elim fun d => d.develop⟩

theorem QuarticModel.maximum {a : Surface (Glued reference)} (k : QuarticModel a)
    (localLaw : k.model.quartic.Realized) {Y : Type} [MetricSpace Y] [CompactSpace Y] (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → CompetitorAt k.model.quartic.chart Y) :
    d.eigenvalue ≤ a.eigenvalue ∧
      (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ Glued reference)) :=
  k.model.maximum localLaw d w

#print axioms QuarticModel.maximum
end
end Klein.Hexagonal.Poisson
