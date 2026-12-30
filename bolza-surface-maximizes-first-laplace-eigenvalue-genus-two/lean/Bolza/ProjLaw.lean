import ProjLawAux
import ProjLawScalar
import ProjFirst

/-! # Symmetry of the first spectral gradients

The exact first eigenspace is invariant under the three isometries.
The projected scalar triple therefore inherits the signed permutations
of the glued sources. Differentiating those relations yields the
first component of the moment transformation law.
-/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

theorem projected_scalar_law
    (law : Mirrors.Law q.orbit.mirrors (q.trials.t.function q.res) Mirrors.T) :
    Mirrors.Law q.orbit.mirrors (fun j => (q.scalar centered iso j).field) Mirrors.T := by
  have blocks (i : Fin 3) : q.res.b.Block q.res.lam (q.orbit.mirrors.pull i) :=
    q.res.block q.orbit.mirrors i (orthogonal_pull _ (iso i))
  exact MirrorGerm.normalized_law law (firstP q.res.lam q.res.b)
    (fun i => (q.cluster centered).some.commute q.res.b _ (blocks i))

theorem projected_law (a : MirrorGerm p q.orbit.mirrors)
    (law : Mirrors.Law q.orbit.mirrors (q.trials.t.function q.res) Mirrors.T)
    (hm : ∀ j, AEStronglyMeasurable (fun x => star (grad p (q.firstRep centered iso j) x)) (area ν)) :
    ∀ i, ∀ᵐ x ∂area ν, ∀ j, q.projectedGradient centered iso j (hm j) (q.orbit.mirrors.g i x) =
      a.phase i x * (if i = 1 then State.vect i (fun k => q.projectedGradient centered iso k (hm k) x) j
        else star (State.vect i (fun k => q.projectedGradient centered iso k (hm k) x) j)) :=
  a.gradient_law q.res.calculus _ (q.projected_scalar_law centered iso law)
    (q.firstRep centered iso) (q.firstRep_ae centered iso) (q.firstRep_smooth centered iso)
    (fun j => q.projectedGradient centered iso j (hm j))
    (fun j => q.projectedGradient_ae centered iso j (hm j))

#print axioms projected_scalar_law
#print axioms projected_law
end
end Bolza.Quasi.Surface.Realization
