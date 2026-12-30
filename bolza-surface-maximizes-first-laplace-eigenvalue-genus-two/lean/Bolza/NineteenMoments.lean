import NineteenCodeMoments
import EighteenFirstReplace

/-! # From polynomial surface moments to the replacement estimates

The surface interpretation of the register vectors is needed only
for the five contractions below. The same three normalizations are used for
the samples and for their triangle integrals. The Euclidean Dirichlet densities use
the determinant alone, while the scalar mass uses hyperbolic area.
Both weights count all 96 triangles. -/
namespace Bolza.First.Fields
open MeasureTheory Cub.Trace
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {A B G : Type} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : TrialIntegrals} {d : ProjectionLoss r.q} (p : Fields A B G r d)

def squareMoment (F : ℝ → ℝ → ℝ) :=
  ∫ x in Set.Icc (0:ℝ) 1, ∫ y in Set.Icc (0:ℝ) 1, F x y

/-- The geometric input compares the polynomial samples directly with
the reference triangle. It makes no assertion about corrected fields. -/
structure PolynomialMoments : Prop where
  signed : p.signed false =
    (squareMoment fun x y => weight x y * firstSplit x y) / (3*r.q*r.f^2)
  energy : p.energy false =
    (squareMoment fun x y => weight x y * (2 * meanMu x y * firstEnergy x y / 3)) / (r.q^2*r.f^2)
  scalar : p.scalar false =
    (squareMoment fun x y => 96 * area x y * (meanMu x y * (∑ i, (T x y i)^2) / 3)) / (r.q^2*r.f^2)
  coupling : p.coupling false =
    (squareMoment fun x y => weight x y * mixed x y) / (r.q*r.f*r.h)
  pairEnergy : p.pairEnergy false =
    (squareMoment fun x y => weight x y * Cub.Trace.pairEnergy x y) / (2*r.h^2)

private theorem realized {j : ℕ} {F : ℝ → ℝ → ℝ}
    (e : ∀ x y, Cub.trial.density j x y = F x y) : squareMoment F = Cub.I j :=
  congrArg squareMoment (funext fun x => funext fun y => (e x y).symm)

theorem tiles_of_moments (m : p.PolynomialMoments) : p.Tiles := by
  obtain ⟨_,_,_,e₄,e₆,e₇,e₈,e₉⟩ := r.identify
  constructor
  · exact m.signed.trans (congrArg (· / _) ((realized densitySplit).trans e₆.symm))
  · exact m.energy.trans (congrArg (· / _) ((realized densityWeighted).trans e₇.symm))
  · exact m.scalar.trans (congrArg (· / _) ((realized densityMass).trans e₈.symm))
  · exact m.coupling.trans (congrArg (· / _) ((realized densityMixed).trans e₉.symm))
  · exact m.pairEnergy.trans (congrArg (· / _) ((realized densityCorr).trans e₄.symm))

#print axioms tiles_of_moments
end
end Bolza.First.Fields
